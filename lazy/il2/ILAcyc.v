(** * ILAcyc.v — acyclicity and the age ordering, with global thunks
    (DESIGN.md §4.3, R0 E7, R1 C8/F4, R3 C24)

    M1, ported from [model/theories/ILAcyc.v] (reachability, [uok],
    [acyc], [ainv]), [ILChildAcc.v] ([fo]: fields are older) and
    [ILLive.v] ([kfv]: the live environment entries of a code).  The old
    [glob_ok] ("the globals reach no unevaluated thunk", [ILAcyc.v:494]) is
    *false by design* now — a δ slot is an unevaluated thunk — and is
    replaced by the age ordering of E7 with F4 (C8), stated on atoms:

    - [fo] (E7, [ILChildAcc.fo]): every live field of an object is older
      than the object, except an evaluated thunk's value;
    - [uok] (E7, the existing clause): nothing above an update frame
      reaches its thunk; [acyc] (C26, the old form): no thunk's live
      fields reach the thunk;
    - [glob_heap] (the linker half, E7; C24's [glob_below] on the heap):
      the object in global [g]'s slot mentions only atoms [< g] in its
      code, and its live fields reach only objects that do, and no global
      slot [>= g];
    - [upd_below] (F4, provenance by global, in atom form): above an
      update frame whose thunk satisfies [obj_below n], every value
      reaches only objects [below n] and every code mentions only atoms
      [< n].  For global [g]'s thunk ([obj_below g] by [glob_heap]) this
      says: the code running above [U_g] never executes [GETGLOBAL g] and
      nothing above [U_g] reaches [g]'s slot — re-entrance of [G g] is
      excluded statically, and the value [UPDATE] stores is again [below
      g], which re-establishes [glob_heap].  [ILProgress.global_thunk_stuck]'s
      cycle is unreachable.

    F4 as written at R1 ("every code word above [U_g] is a subterm of
    [glob g'] for some [g' <= g]") is stronger than needed; what the
    argument uses is its consequence on atoms, which is what is stated
    (R4 checks the formulation, C8).  Reachability is *live* (closures
    reach the entries their code's [fvs] name), as the old [lvals]. *)

From Stdlib Require Import List Arith PArith Lia FinFun.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv ILSim ILAcycBase.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Live fields and reachability *)

Definition vloc (v : ilvalue) : option iloc :=
  match v with Vblk l | Vfixc l _ => Some l | Vdummy => None end.

Definition lenv (I : list nat) (rho : list ilvalue) : list ilvalue :=
  flat_map (fun i => match nth_error rho i with Some v => [v] | None => [] end) I.

Definition unshift (d : nat) (l : list nat) : list nat :=
  map (fun i => i - d) (filter (fun i => Nat.leb d i) l).

Definition switch_code (ci : cinfo) (pars : list il) (pr : il) (brs : list (list (aname * option il) * il)) : il :=
  Icase ci pars pr (Ictor 0) brs.

(** All fields of an object. *)
Definition atom_ovals (a : ilatom) : list ilvalue :=
  match a with
  | Aid _ | Actor _ => []
  | Aclos v | Aproj _ v | Aapp v => [v]
  | Alet _ _ _ _ rho => rho
  | Afix r f => [r; f]
  | Aswitch _ _ _ v _ rho => v :: rho
  end.

Definition ovals (o : ilobj) : list ilvalue :=
  match o with
  | Oclos _ rho | Ofix _ rho => rho
  | Opap f args _ => f :: args
  | Othunk _ ov _ rho => match ov with Some v => v :: rho | None => rho end
  | Oblock _ _ prho fs => prho ++ fs
  | Oprod _ vA vB => [vA; vB]
  | Oaccu a args => atom_ovals a ++ args
  end.

(** The live fields: what the machine, the decoding and the readback can
    read — environments at their code's [fvs] only (annotations
    included: the readback runs them, and the decoding substitutes
    them). *)
Definition latom (a : ilatom) : list ilvalue :=
  match a with
  | Alet na d A b rho => lenv (fvs 0 (Ilet na d A b)) rho
  | Aswitch ci pars pr v brs rho => v :: lenv (fvs 0 (switch_code ci pars pr brs)) rho
  | _ => atom_ovals a
  end.

Definition lvals (o : ilobj) : list ilvalue :=
  match o with
  | Oclos t rho => lenv (fvs 0 t) rho
  | Ofix mfix rho => lenv (fvs 0 (Ifix mfix 0)) rho
  | Othunk _ ov p rho => match ov with Some v => v :: lenv (fvs 0 p) rho | None => lenv (fvs 0 p) rho end
  | Oblock _ pars prho fs => lenv (flat_map (fvs 0) pars) prho ++ fs
  | Oaccu a args => latom a ++ args
  | _ => ovals o
  end.

Inductive reach (h : ilheap) : ilvalue -> iloc -> Prop :=
| reach_here : forall v l, vloc v = Some l -> reach h v l
| reach_step : forall v l0 o u x, vloc v = Some l0 -> ih_get h l0 = Some o -> In u (lvals o) ->
    reach h u x -> reach h v x.

Definition valloc (h : ilheap) (v : ilvalue) : Prop :=
  forall l, vloc v = Some l -> ih_get h l <> None.

Definition heap_alloc (h : ilheap) : Prop :=
  forall l o v, ih_get h l = Some o -> In v (ovals o) -> valloc h v.

(** ** 2. The environment entries a code can read ([ILLive.kfv]) *)

Fixpoint opf (o : iop) : list nat -> list nat :=
  let fix KL (k : icont) : list nat := match k with nil => nil | o' :: k' => opf o' (KL k') end in
  match o with
  | OPeval u => fun r => fvs 0 u ++ r
  | OPaccess i => fun r => i :: r
  | OPletbind _ A => fun r => fvs 0 A ++ unshift 1 r
  | OPunbind j => fun r => map (fun i => i + j) r
  | OPpushretaddr k1 => fun r => KL k1 ++ r
  | OPgrab t _ => fun r => fvs 0 t ++ unshift (nest_arity t) r
  | OPgrabrec _ t => fun r => fvs 0 t ++ r
  | OPbindfields _ pars ctx => fun r => flat_map (fvs 0) pars ++ unshift (length ctx) r
  | OPclosure t => fun r => fvs 0 t ++ r
  | OPclosurerec mfix i => fun r => fvs 0 (Ifix mfix i) ++ r
  | OPmakeblock _ pars _ => fun r => flat_map (fvs 0) pars ++ r
  | OPswitch ci pars pr brs bk => fun r => fvs 0 (switch_code ci pars pr brs) ++ KL bk ++ r
  | OPmakeswitch ci pars pr brs => fun r => fvs 0 (switch_code ci pars pr brs) ++ r
  | OPlazy p => fun r => fvs 0 p ++ r
  | _ => fun r => r
  end.

Fixpoint kfv (k : icont) : list nat := match k with nil => nil | o :: k' => opf o (kfv k') end.

(** The atoms a code mentions (it may execute [GETGLOBAL] on them). *)
Fixpoint opa (o : iop) : list nat :=
  let fix KA (k : icont) : list nat := match k with nil => nil | o' :: k' => opa o' ++ KA k' end in
  match o with
  | OPeval u => atoms_of u
  | OPgetglobal g => [g]
  | OPletbind _ A => atoms_of A
  | OPpushretaddr k1 => KA k1
  | OPgrab t _ | OPgrabrec _ t | OPclosure t | OPlazy t => atoms_of t
  | OPbindfields ci pars ctx => atoms_of (Icase ci pars (Ictor 0) (Ictor 0) [(ctx, Ictor 0)])
  | OPclosurerec mfix i => atoms_of (Ifix mfix i)
  | OPmakeblock _ pars _ => flat_map atoms_of pars
  | OPswitch ci pars pr brs bk => atoms_of (switch_code ci pars pr brs) ++ KA bk
  | OPmakeswitch ci pars pr brs => atoms_of (switch_code ci pars pr brs)
  | _ => []
  end.

Definition code_atoms (k : icont) : list nat := flat_map opa k.

(** The atoms an object's code mentions ([Aid g]'s is its slot's, below). *)
Definition obj_atoms (o : ilobj) : list nat :=
  match o with
  | Oclos t _ | Othunk _ _ t _ => atoms_of t
  | Ofix mfix _ => atoms_of (Ifix mfix 0)
  | Oblock _ pars _ _ => flat_map atoms_of pars
  | Oaccu (Alet na d A b _) _ => atoms_of (Ilet na d A b)
  | Oaccu (Aswitch ci pars pr _ brs _) _ => atoms_of (switch_code ci pars pr brs)
  | _ => []
  end.

(** ** 3. The invariant *)

Section Acyc.
Variable c : ilconfig.

Definition is_unev_at (h : ilheap) (x : iloc) : Prop :=
  exists tg p rho, ih_get h x = Some (Othunk tg None p rho).

(** E7, R4 (C26, the old form): no thunk's live fields (its environment
    at [fvs p], and its value once evaluated) reach it. *)
Definition acyc (h : ilheap) : Prop :=
  forall l tg ov p rho, ih_get h l = Some (Othunk tg ov p rho) ->
    forall u, In u (lvals (Othunk tg ov p rho)) -> ~ reach h u l.

(** E7 ([ILChildAcc.fo]): every live field is older, but an evaluated
    thunk's value. *)
Definition fo (h : ilheap) : Prop :=
  forall l o v l', ih_get h l = Some o -> In v (lvals o) -> vloc v = Some l' ->
    (l' < l)%positive \/ exists tg p rho, o = Othunk tg (Some v) p rho.

(** Everything [v] reaches mentions only atoms [< n] and is no global slot
    [>= n]. *)
Definition below (h : ilheap) (n : nat) (v : ilvalue) : Prop :=
  forall l o, reach h v l -> ih_get h l = Some o ->
    Forall (fun g => g < n) (obj_atoms o) /\ forall g, gslot c g l -> g < n.

(** The object at [x] (not [x] itself) is below [n]. *)
Definition obj_below (h : ilheap) (n : nat) (x : iloc) : Prop :=
  exists o, ih_get h x = Some o /\ Forall (fun g => g < n) (obj_atoms o) /\ Forall (below h n) (lvals o).

(** The linker half (E7), on the heap: global [g]'s object is below [g]. *)
Definition glob_heap (h : ilheap) : Prop := forall g l, gslot c g l -> obj_below h g l.

Definition slot_vals (x : islot) : list ilvalue := match x with Sarg v => [v] | Sframe _ f e _ => f :: e end.
Definition stack_vals (stk : list islot) : list ilvalue := concat (map slot_vals stk).

(** The heads that ignore the accumulator. *)
Fixpoint reads_accu (k : icont) : bool :=
  match k with
  | OPpushretaddr _ :: k' => reads_accu k'
  | OPeval _ :: _ | OPaccess _ :: _ | OPgetglobal _ :: _ | OPclosure _ :: _ | OPclosurerec _ _ :: _
  | OPctor _ :: _ | OPmakeblock _ _ 0 :: _ | OPlazy _ :: _ | nil => false
  | _ => true
  end.

Definition roots (s : istate) : list ilvalue :=
  (if reads_accu (is_code s) then [is_accu s] else []) ++ is_fn s :: lenv (kfv (is_code s)) (is_env s).

(** E7 ([ai_uok]): nothing above an update frame reaches its thunk. *)
Fixpoint uok (h : ilheap) (above : list ilvalue) (stk : list islot) : Prop :=
  match stk with
  | nil => True
  | Sarg v :: tl => uok h (v :: above) tl
  | Sframe code f e n :: tl =>
      (code = OPupdate :: nil -> forall l, f = Vblk l -> is_unev_at h l /\ forall v, In v above -> ~ reach h v l) /\
      uok h (f :: lenv (kfv code) e ++ above) tl
  end.

(** F4 (C8), in atom form: above an update frame for a thunk that is
    [obj_below n], values are [below n] and codes mention atoms [< n]. *)
Fixpoint upd_below (h : ilheap) (above : list ilvalue) (codes : list nat) (stk : list islot) : Prop :=
  match stk with
  | nil => True
  | Sarg v :: tl => upd_below h (v :: above) codes tl
  | Sframe code f e n :: tl =>
      (code = OPupdate :: nil -> forall l m, f = Vblk l -> obj_below h m l ->
         Forall (below h m) above /\ Forall (fun g => g < m) codes) /\
      upd_below h (f :: lenv (kfv code) e ++ above) (code_atoms code ++ codes) tl
  end.

Definition all_vals (s : istate) : list ilvalue := is_accu s :: is_fn s :: is_env s ++ stack_vals (is_stack s).

Record ainv (s : istate) : Prop := mkainv {
  ai_heap  : heap_alloc (is_heap s) ;
  ai_vals  : Forall (valloc (is_heap s)) (all_vals s) ;
  ai_acyc  : acyc (is_heap s) ;
  ai_fo    : fo (is_heap s) ;
  ai_glob  : glob_heap (is_heap s) ;
  ai_uok   : uok (is_heap s) (roots s) (is_stack s) ;
  ai_below : upd_below (is_heap s) (roots s) (code_atoms (is_code s)) (is_stack s) ;
  ai_upd   : forall k l, is_code s = OPupdate :: k -> is_fn s = Vblk l ->
               is_unev_at (is_heap s) l /\ ~ reach (is_heap s) (is_accu s) l /\
               forall m, obj_below (is_heap s) m l -> below (is_heap s) m (is_accu s)
}.

(** The initial heap: allocated, acyclic, age-ordered, the linker half. *)
Definition heap_ok (h : ilheap) (env : list ilvalue) : Prop :=
  heap_alloc h /\ acyc h /\ fo h /\ glob_heap h /\ Forall (valloc h) env.

End Acyc.

(** ** 4. Proofs (M1)

    The helper development, in its own module (not exported by [Import
    ILAcyc]): reachability and [below] under heap growth and under
    [UPDATE]; the stack clauses [uok]/[upd_below] under new roots
    ([uok_gen], [upd_below_gen]); covered values [cv] (reach no
    update-frame thunk the old roots do not reach, [below m] whenever the
    old roots are and the old code mentions atoms [< m]); the assembly
    lemmas ([ai_top], [ai_pop], [ai_enter], [ai_force], [ai_update]); the
    per-row step ([acyc_step_dev]); runs, the read-through bound and the
    well-foundedness of [lchild] ([ILChildAcc]'s argument). *)

Module AcycProofs.

(** * Proofs of [ILAcyc] — part 1: reachability, [below], the stack clauses *)

(** ** Live fields *)

Lemma In_lenv : forall I rho v, In v (lenv I rho) <-> exists i, In i I /\ nth_error rho i = Some v.
Proof.
  intros I rho v. unfold lenv. rewrite in_flat_map. split.
  - intros (i & Hi & Hv). destruct (nth_error rho i) as [w|] eqn:E; [|destruct Hv].
    destruct Hv as [<-|[]]. exists i. auto.
  - intros (i & Hi & E). exists i. split; [exact Hi|]. rewrite E. left. reflexivity.
Qed.

Lemma lenv_mono : forall I1 I2 rho, incl I1 I2 -> incl (lenv I1 rho) (lenv I2 rho).
Proof.
  intros I1 I2 rho H v Hv. apply In_lenv in Hv as (i & Hi & E). apply In_lenv. exists i. auto.
Qed.

Lemma lenv_sub : forall I rho v, In v (lenv I rho) -> In v rho.
Proof. intros I rho v Hv. apply In_lenv in Hv as (i & _ & E). exact (nth_error_In _ _ E). Qed.

Lemma In_unshift : forall d l i, In i (unshift d l) <-> In (i + d) l.
Proof.
  intros d l i. unfold unshift. rewrite in_map_iff. split.
  - intros (j & <- & Hj). apply filter_In in Hj as (Hj & Hle). apply Nat.leb_le in Hle.
    replace (j - d + d) with j by lia. exact Hj.
  - intros H. exists (i + d). split; [lia|]. apply filter_In. split; [exact H|apply Nat.leb_le; lia].
Qed.

Lemma lenv_app : forall I X rho v, In v (lenv I (X ++ rho)) ->
  In v X \/ In v (lenv (unshift (length X) I) rho).
Proof.
  intros I X rho v Hv. apply In_lenv in Hv as (i & Hi & E).
  destruct (Nat.lt_ge_cases i (length X)) as [Hl|Hl].
  - left. rewrite nth_error_app1 in E by exact Hl. exact (nth_error_In _ _ E).
  - right. rewrite nth_error_app2 in E by exact Hl. apply In_lenv. exists (i - length X). split; [|exact E].
    apply In_unshift. replace (i - length X + length X) with i by lia. exact Hi.
Qed.

Lemma lenv_cons : forall I a rho v, In v (lenv I (a :: rho)) ->
  (In 0 I /\ v = a) \/ In v (lenv (unshift 1 I) rho).
Proof.
  intros I a rho v Hv. apply In_lenv in Hv as (i & Hi & E). destruct i as [|i].
  - left. split; [exact Hi|]. injection E as ->. reflexivity.
  - right. apply In_lenv. exists i. split; [apply In_unshift; rewrite Nat.add_1_r; exact Hi|exact E].
Qed.

Lemma lenv_drop : forall I rho j rho' v, idrop j rho = Some rho' -> In v (lenv I rho') ->
  In v (lenv (map (fun i => i + j) I) rho).
Proof.
  intros I rho j; revert rho. induction j as [|j IH]; intros rho rho' v E Hv; cbn in E.
  - injection E as <-. apply In_lenv in Hv as (i & Hi & Ei). apply In_lenv. exists i.
    split; [apply in_map_iff; exists i; split; [lia|exact Hi]|exact Ei].
  - destruct rho as [|x rho]; [discriminate|]. pose proof (IH rho rho' v E Hv) as H.
    apply In_lenv in H as (i & Hi & Ei). apply in_map_iff in Hi as (i0 & <- & Hi0).
    apply In_lenv. exists (i0 + S j). split; [apply in_map_iff; exists i0; auto|].
    replace (i0 + S j) with (S (i0 + j)) by lia. exact Ei.
Qed.

Lemma lenv_nil : forall I, lenv I [] = [].
Proof. induction I as [|i I IH]; [reflexivity|]. destruct i; exact IH. Qed.

Lemma lenv_app_idx : forall I1 I2 rho, lenv (I1 ++ I2) rho = lenv I1 rho ++ lenv I2 rho.
Proof. intros. unfold lenv. apply flat_map_app. Qed.

Lemma lvals_sub : forall o u, In u (lvals o) -> In u (ovals o).
Proof.
  intros [t rho|f args sk|mfix rho|tg [v|] p rho|r pars prho fs|na vA vB|a args] u H; cbn in *;
    try exact (lenv_sub _ _ _ H); try exact H.
  - destruct H as [<-|H]; [left; reflexivity|right; exact (lenv_sub _ _ _ H)].
  - apply in_app_iff in H as [H|H]; apply in_app_iff; [left; exact (lenv_sub _ _ _ H)|right; exact H].
  - apply in_app_iff in H as [H|H]; apply in_app_iff; [left|right; exact H].
    destruct a; cbn in *; auto.
    + exact (lenv_sub _ _ _ H).
    + destruct H as [<-|H]; [left; reflexivity|right; exact (lenv_sub _ _ _ H)].
Qed.

(** ** Reachability *)

Section Reach.
Variable h : ilheap.

Lemma reach_obj : forall v x o u y, reach h v x -> ih_get h x = Some o -> In u (lvals o) ->
  reach h u y -> reach h v y.
Proof.
  intros v x o u y H. revert o u y.
  induction H as [v l E|v l0 o0 u0 x E G I R IH]; intros o u y Go Iu Ry.
  - eapply reach_step; eauto.
  - eapply reach_step; eauto.
Qed.

Lemma reach_field : forall v l o u x, vloc v = Some l -> ih_get h l = Some o -> In u (lvals o) ->
  reach h u x -> reach h v x.
Proof. intros; eapply reach_step; eauto. Qed.

Lemma reach_vloc : forall v x, reach h v x -> exists l, vloc v = Some l.
Proof. intros v x R; destruct R; eauto. Qed.

Lemma reach_dummy : forall x, ~ reach h Vdummy x.
Proof. intros x R. destruct (reach_vloc _ _ R) as (l & E). discriminate. Qed.

Lemma heap_alloc_l : forall l o v, heap_alloc h -> ih_get h l = Some o -> In v (lvals o) -> valloc h v.
Proof. intros l o v Hh G I. eapply Hh; [exact G|apply lvals_sub; exact I]. Qed.

Lemma reach_valloc : forall v x, heap_alloc h -> valloc h v -> reach h v x -> ih_get h x <> None.
Proof.
  intros v x Hh Hv H. induction H as [v l E|v l0 o u x E G I R IH].
  - apply Hv; exact E.
  - apply IH. eapply heap_alloc_l; eauto.
Qed.

Lemma deref_reach : forall v o u x, deref h v = Some o -> In u (lvals o) -> reach h u x -> reach h v x.
Proof.
  intros [l|l i|] o u x E I R; cbn in E; [| |discriminate]; eapply reach_step; eauto; reflexivity.
Qed.

Lemma deref_vloc : forall v o, deref h v = Some o -> exists l, vloc v = Some l /\ ih_get h l = Some o.
Proof. intros [l|l i|] o E; cbn in E; [| |discriminate]; eexists; split; [reflexivity|exact E| reflexivity|exact E]. Qed.

Lemma read_through_reach : forall n v w x, il_read_through n h v = Some w -> reach h w x -> reach h v x.
Proof.
  induction n as [|n IH]; intros v w x E R; [discriminate|]. cbn in E.
  destruct v as [l|l i|]; try (injection E as <-; exact R).
  destruct (ih_get h l) as [[| | |tg [u|] p rho| | |]|] eqn:G; try (injection E as <-; exact R).
  eapply reach_step; [reflexivity|exact G|left; reflexivity|exact (IH _ _ _ E R)].
Qed.

Lemma fixc_reach : forall l j x, reach h (Vfixc l j) x -> forall v, vloc v = Some l -> reach h v x.
Proof.
  intros l j x R v E. inversion R; subst; cbn in *.
  - injection H as <-. apply reach_here; exact E.
  - injection H as <-. eapply reach_step; [exact E|eassumption|eassumption|eassumption].
Qed.

Lemma valloc_deref : forall v o, heap_alloc h -> deref h v = Some o -> Forall (valloc h) (ovals o).
Proof.
  intros v o Hh E. destruct (deref_vloc _ _ E) as (l & _ & G).
  apply Forall_forall; intros u I; eapply Hh; eauto.
Qed.

Lemma valloc_read_through : forall n v w, heap_alloc h -> valloc h v ->
  il_read_through n h v = Some w -> valloc h w.
Proof.
  induction n as [|n IH]; intros v w Hh Hv E; [discriminate|]. cbn in E.
  destruct v as [l|l i|]; try (injection E as <-; exact Hv).
  destruct (ih_get h l) as [[| | |tg [u|] p rho| | |]|] eqn:G; try (injection E as <-; exact Hv).
  apply (IH u); [exact Hh| |exact E]. eapply Hh; [exact G|left; reflexivity].
Qed.

Lemma valloc_dummy : valloc h Vdummy.
Proof. intros l E; discriminate. Qed.

End Reach.

(** ** Heap extension ([hsub]) *)

Section Ext.
Variables (h h' : ilheap).
Hypothesis Hs : hsub h h'.

Lemma reach_ext : forall v x, reach h v x -> reach h' v x.
Proof.
  intros v x R. induction R as [v l E|v l0 o u x E G I R IH]; [apply reach_here; exact E|].
  eapply reach_step; [exact E|exact (Hs _ _ G)|exact I|exact IH].
Qed.

Hypothesis Hh : heap_alloc h.

Lemma reach_ext_old : forall v x, valloc h v -> reach h' v x -> reach h v x.
Proof.
  intros v x Hv R. induction R as [v l E|v l0 o u x E G I R IH]; [apply reach_here; exact E|].
  destruct (ih_get h l0) as [o'|] eqn:G'; [|exfalso; exact (Hv l0 E G')].
  rewrite (Hs _ _ G') in G. injection G as <-.
  eapply reach_step; [exact E|exact G'|exact I|]. apply IH. exact (heap_alloc_l h _ _ _ Hh G' I).
Qed.

Lemma valloc_ext : forall v, valloc h v -> valloc h' v.
Proof.
  intros v Hv l E G. destruct (ih_get h l) as [o|] eqn:G0; [|exact (Hv l E G0)].
  rewrite (Hs _ _ G0) in G. discriminate.
Qed.

Lemma unev_ext : forall x, is_unev_at h x -> is_unev_at h' x.
Proof. intros x (tg & p & rho & G). exists tg, p, rho. exact (Hs _ _ G). Qed.

End Ext.

(** ** [below] *)

Section Below.
Variable c : ilconfig.

Lemma below_lt : forall h n m v, below c h n v -> n <= m -> below c h m v.
Proof.
  intros h n m v B Le l o R G. destruct (B l o R G) as (B1 & B2). split.
  - eapply Forall_impl; [|exact B1]. intros g; cbn; lia.
  - intros g Gs. specialize (B2 g Gs). lia.
Qed.

Lemma below_reach : forall h m u v, (forall x, reach h u x -> reach h v x) -> below c h m v -> below c h m u.
Proof. intros h m u v R B l o Ru G. exact (B l o (R l Ru) G). Qed.

Lemma below_dummy : forall h m, below c h m Vdummy.
Proof. intros h m l o R. exfalso. exact (reach_dummy h l R). Qed.

Lemma below_obj : forall h m v x o, below c h m v -> reach h v x -> ih_get h x = Some o ->
  Forall (fun g => g < m) (obj_atoms o) /\ Forall (below c h m) (lvals o).
Proof.
  intros h m v x o B R G. split; [exact (proj1 (B x o R G))|].
  apply Forall_forall. intros u Iu l o' Ru G'. exact (B l o' (reach_obj h v x o u l R G Iu Ru) G').
Qed.

Lemma below_obj_below : forall h m v x o, below c h m v -> reach h v x -> ih_get h x = Some o -> obj_below c h m x.
Proof. intros h m v x o B R G. exists o. split; [exact G|]. exact (below_obj h m v x o B R G). Qed.

(** A value whose object is below, and which is no slot [>= m]. *)
Lemma below_intro : forall h m v l o, vloc v = Some l -> ih_get h l = Some o ->
  Forall (fun g => g < m) (obj_atoms o) -> Forall (below c h m) (lvals o) -> (forall g, gslot c g l -> g < m) ->
  below c h m v.
Proof.
  intros h m v l o E G A L S y oy R Gy. inversion R as [v0 l1 E1|v0 l0 o0 u y0 E1 G1 I R1]; subst.
  - rewrite E in E1. injection E1 as <-. rewrite G in Gy. injection Gy as <-. split; [exact A|exact S].
  - rewrite E in E1. injection E1 as <-. rewrite G in G1. injection G1 as <-.
    rewrite Forall_forall in L. exact (L u I y oy R1 Gy).
Qed.

Lemma below_ext : forall h h' m v, hsub h h' -> heap_alloc h -> valloc h v -> below c h m v -> below c h' m v.
Proof.
  intros h h' m v Hs Hh Hv B l o R G. pose proof (reach_ext_old h h' Hs Hh v l Hv R) as R0.
  destruct (ih_get h l) as [o'|] eqn:G0; [|exfalso; exact (reach_valloc h v l Hh Hv R0 G0)].
  rewrite (Hs _ _ G0) in G. injection G as ->. exact (B l o R0 G0).
Qed.

Lemma below_ext_back : forall h h' m v, hsub h h' -> below c h' m v -> below c h m v.
Proof. intros h h' m v Hs B l o R G. exact (B l o (reach_ext h h' Hs v l R) (Hs _ _ G)). Qed.

Lemma obj_below_ext_back : forall h h' m l, hsub h h' -> heap_alloc h -> ih_get h l <> None ->
  obj_below c h' m l -> obj_below c h m l.
Proof.
  intros h h' m l Hs Hh N (o & G & A & L). destruct (ih_get h l) as [o'|] eqn:G0; [|congruence].
  rewrite (Hs _ _ G0) in G. injection G as ->. exists o. split; [exact G0|]. split; [exact A|].
  eapply Forall_impl; [|exact L]. intros u. apply below_ext_back. exact Hs.
Qed.

Lemma obj_below_ext : forall h h' m l, hsub h h' -> heap_alloc h -> obj_below c h m l -> obj_below c h' m l.
Proof.
  intros h h' m l Hs Hh (o & G & A & L). exists o. split; [exact (Hs _ _ G)|]. split; [exact A|].
  apply Forall_forall. intros u Iu. apply (below_ext h h'); [exact Hs|exact Hh| |].
  - exact (heap_alloc_l h _ _ _ Hh G Iu).
  - rewrite Forall_forall in L. exact (L u Iu).
Qed.

Lemma glob_heap_alloc : forall h g l, glob_heap c h -> gslot c g l -> ih_get h l <> None.
Proof. intros h g l Hg Gs. destruct (Hg g l Gs) as (o & G & _). congruence. Qed.

End Below.

(** ** The stack clauses *)

Definition upd_locs (stk : list islot) : list iloc :=
  flat_map (fun x => match x with
                     | Sframe (OPupdate :: nil) (Vblk l) _ _ => [l]
                     | _ => []
                     end) stk.

Lemma stack_vals_args : forall vs stk, stack_vals (map Sarg vs ++ stk) = vs ++ stack_vals stk.
Proof. induction vs as [|v vs IH]; intros stk; [reflexivity|]. cbn. f_equal. apply IH. Qed.

Lemma stack_vals_frame : forall code f e n tl, stack_vals (Sframe code f e n :: tl) = f :: e ++ stack_vals tl.
Proof. reflexivity. Qed.

Lemma upd_locs_args : forall vs stk, upd_locs (map Sarg vs ++ stk) = upd_locs stk.
Proof. induction vs; intros; [reflexivity|]. cbn. apply IHvs. Qed.

Lemma upd_locs_frame : forall code f e n tl x, In x (upd_locs tl) -> In x (upd_locs (Sframe code f e n :: tl)).
Proof.
  intros code f e n tl x I. cbn. destruct code as [|[] [|]]; try exact I. destruct f; try exact I. right; exact I.
Qed.

Lemma uok_args : forall h A vs stk, uok h A (map Sarg vs ++ stk) <-> uok h (rev vs ++ A) stk.
Proof.
  intros h A vs; revert A. induction vs as [|v vs IH]; intros A stk; [reflexivity|].
  cbn. rewrite IH. cbn. rewrite <- app_assoc. reflexivity.
Qed.

Lemma upd_below_args : forall c h A C vs stk, upd_below c h A C (map Sarg vs ++ stk) <-> upd_below c h (rev vs ++ A) C stk.
Proof.
  intros c h A C vs; revert A. induction vs as [|v vs IH]; intros A stk; [reflexivity|].
  cbn. rewrite IH. cbn. rewrite <- app_assoc. reflexivity.
Qed.

Lemma uok_thunks : forall h A stk x, uok h A stk -> In x (upd_locs stk) -> is_unev_at h x.
Proof.
  intros h A stk; revert A. induction stk as [|[v|code f e n] tl IH]; intros A x U I; [destruct I| |].
  - cbn in U, I. eapply IH; eauto.
  - cbn in U, I. destruct U as (U1 & U2).
    destruct code as [|[] [|]]; try (eapply IH; eauto; fail).
    destruct f as [l|l i|]; try (eapply IH; eauto; fail).
    cbn in I. destruct I as [<-|I]; [exact (proj1 (U1 eq_refl _ eq_refl))|eapply IH; eauto].
Qed.

Lemma uok_not_reach : forall h A stk x v, uok h A stk -> In x (upd_locs stk) -> In v A -> ~ reach h v x.
Proof.
  intros h A stk; revert A. induction stk as [|[w|code f e n] tl IH]; intros A x v U I Iv; [destruct I| |].
  - cbn in U, I. eapply IH; [exact U|exact I|right; exact Iv].
  - cbn in U, I. destruct U as (U1 & U2).
    assert (Rec : In x (upd_locs tl) -> ~ reach h v x)
      by (intros Ix; eapply IH; [exact U2|exact Ix|right; apply in_or_app; right; exact Iv]).
    destruct code as [|[] [|]]; try (apply Rec; exact I).
    destruct f as [l|l i|]; try (apply Rec; exact I).
    cbn in I. destruct I as [<-|I]; [exact (proj2 (U1 eq_refl _ eq_refl) v Iv)|apply Rec; exact I].
Qed.

Lemma upd_below_locs : forall c h A C stk x m, upd_below c h A C stk -> In x (upd_locs stk) ->
  obj_below c h m x -> Forall (fun g => g < m) C.
Proof.
  intros c h A C stk; revert A C. induction stk as [|[w|code f e n] tl IH]; intros A C x m U I B; [destruct I| |].
  - cbn in U, I. eapply IH; eauto.
  - cbn in U, I. destruct U as (U1 & U2).
    assert (Rec : In x (upd_locs tl) -> Forall (fun g => g < m) C).
    { intros Ix. pose proof (IH _ _ x m U2 Ix B) as H. apply Forall_app in H. exact (proj2 H). }
    destruct code as [|[] [|]]; try (apply Rec; exact I).
    destruct f as [l|l i|]; try (apply Rec; exact I).
    cbn in I. destruct I as [<-|I]; [exact (proj2 (U1 eq_refl _ _ eq_refl B))|apply Rec; exact I].
Qed.

(** The general transfer: a new heap and new roots. *)

Definition covr (h : ilheap) (A : list ilvalue) (U : list iloc) (h' : ilheap) (v : ilvalue) : Prop :=
  forall x, In x U -> reach h' v x -> exists a, In a A /\ reach h a x.

Definition covb (c : ilconfig) (h : ilheap) (A : list ilvalue) (C : list nat) (h' : ilheap) (v : ilvalue) : Prop :=
  forall m, Forall (below c h m) A -> Forall (fun g => g < m) C -> below c h' m v.

Definition cdom (c : ilconfig) (h : ilheap) (A : list ilvalue) (C C' : list nat) : Prop :=
  forall m, Forall (below c h m) A -> Forall (fun g => g < m) C -> Forall (fun g => g < m) C'.

Lemma uok_gen : forall h h' stk A A', uok h A stk ->
  (forall l, In l (upd_locs stk) -> is_unev_at h l -> is_unev_at h' l) ->
  (forall v x, In v (stack_vals stk) -> In x (upd_locs stk) -> reach h' v x ->
     reach h v x \/ exists a, In a A /\ reach h a x) ->
  (forall v, In v A' -> covr h A (upd_locs stk) h' v) ->
  uok h' A' stk.
Proof.
  intros h h' stk. induction stk as [|[w|code f e n] tl IH]; intros A A' U Hu Hs Hc; [exact I| |].
  - cbn in U |- *. apply (IH (w :: A)); [exact U| | |].
    + intros l Il. apply Hu. exact Il.
    + intros v x Iv Ix R. destruct (Hs v x (or_intror Iv) Ix R) as [R'|(a & Ia & Ra)]; [left; exact R'|].
      right. exists a. split; [right; exact Ia|exact Ra].
    + intros v [Ev|Iv] x Ix R.
      * subst v. destruct (Hs w x (or_introl eq_refl) Ix R) as [R'|(a & Ia & Ra)].
        -- exists w. split; [left; reflexivity|exact R'].
        -- exists a. split; [right; exact Ia|exact Ra].
      * destruct (Hc v Iv x Ix R) as (a & Ia & Ra). exists a. split; [right; exact Ia|exact Ra].
  - cbn in U |- *. destruct U as (U1 & U2).
    assert (HsF : forall v x, In v (f :: e ++ stack_vals tl) -> In x (upd_locs (Sframe code f e n :: tl)) ->
                   reach h' v x -> reach h v x \/ exists a, In a A /\ reach h a x) by exact Hs.
    split.
    + intros Ec l Ef. subst code f. destruct (U1 eq_refl l eq_refl) as (T & N).
      assert (Il : In l (upd_locs (Sframe [OPupdate] (Vblk l) e n :: tl))) by (left; reflexivity).
      split; [exact (Hu l Il T)|].
      intros v Iv R. destruct (Hc v Iv l Il R) as (a & Ia & Ra). exact (N a Ia Ra).
    + apply (IH (f :: lenv (kfv code) e ++ A)); [exact U2| | |].
      * intros l Il. apply Hu. apply upd_locs_frame. exact Il.
      * intros v x Iv Ix R. destruct (HsF v x (or_intror (in_or_app _ _ _ (or_intror Iv))) (upd_locs_frame _ _ _ _ _ _ Ix) R)
          as [R'|(a & Ia & Ra)]; [left; exact R'|].
        right. exists a. split; [right; apply in_or_app; right; exact Ia|exact Ra].
      * intros v Iv x Ix R. cbn in Iv. rewrite in_app_iff in Iv.
        assert (Ix' := upd_locs_frame code f e n tl x Ix).
        destruct Iv as [Ev|[Iv|Iv]].
        -- subst v. destruct (HsF f x (or_introl eq_refl) Ix' R) as [R'|(a & Ia & Ra)].
           ++ exists f. split; [left; reflexivity|exact R'].
           ++ exists a. split; [right; apply in_or_app; right; exact Ia|exact Ra].
        -- destruct (HsF v x (or_intror (in_or_app _ _ _ (or_introl (lenv_sub _ _ _ Iv)))) Ix' R) as [R'|(a & Ia & Ra)].
           ++ exists v. split; [right; apply in_or_app; left; exact Iv|exact R'].
           ++ exists a. split; [right; apply in_or_app; right; exact Ia|exact Ra].
        -- destruct (Hc v Iv x Ix' R) as (a & Ia & Ra). exists a. split; [right; apply in_or_app; right; exact Ia|exact Ra].
Qed.

Lemma upd_below_gen : forall c h h' stk A C A' C', upd_below c h A C stk ->
  (forall m l, In (Vblk l) (stack_vals stk) -> obj_below c h' m l -> obj_below c h m l) ->
  (forall m v, In v (stack_vals stk) -> below c h m v -> below c h' m v) ->
  (forall m, Forall (below c h m) A -> Forall (fun g => g < m) C ->
     Forall (below c h' m) A' /\ Forall (fun g => g < m) C') ->
  upd_below c h' A' C' stk.
Proof.
  intros c h h' stk. induction stk as [|[w|code f e n] tl IH]; intros A C A' C' U Ho Hb Hd; [exact I| |].
  - cbn in U |- *. apply (IH (w :: A) C); [exact U| | |].
    + intros m l Il. apply Ho. right; exact Il.
    + intros m v Iv. apply Hb. right; exact Iv.
    + intros m FA FC. inversion FA as [|? ? Bw FA']; subst. destruct (Hd m FA' FC) as (FA'' & FC'').
      split; [constructor; [apply Hb; [left; reflexivity|exact Bw]|exact FA'']|exact FC''].
  - cbn in U |- *. destruct U as (U1 & U2). split.
    + intros Ec l m Ef B. subst f. destruct (U1 Ec l m eq_refl (Ho m l (or_introl eq_refl) B)) as (X & Y).
      exact (Hd m X Y).
    + apply (IH _ _ _ _ U2).
      * intros m l Il. apply Ho. right. apply in_or_app. right. exact Il.
      * intros m v Iv. apply Hb. right. apply in_or_app. right. exact Iv.
      * intros m FA FC. inversion FA as [|? ? Bf FA1]; subst. apply Forall_app in FA1 as (FE & FA').
        apply Forall_app in FC as (FCc & FC').
        destruct (Hd m FA' FC') as (FA'' & FC'').
        split; [|apply Forall_app; split; assumption].
        constructor; [apply Hb; [left; reflexivity|exact Bf]|].
        apply Forall_app; split; [|exact FA''].
        apply Forall_forall. intros u Iu. apply Hb; [right; apply in_or_app; left; exact (lenv_sub _ _ _ Iu)|].
        rewrite Forall_forall in FE. exact (FE u Iu).
Qed.

(** ** The code: [kfv], [code_atoms], [reads_accu] *)

Lemma kfv_KL : forall k, (fix KL (k : icont) : list nat := match k with nil => nil | o' :: k' => opf o' (KL k') end) k = kfv k.
Proof. induction k as [|o k IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma atoms_KA : forall k, (fix KA (k : icont) : list nat := match k with nil => nil | o' :: k' => opa o' ++ KA k' end) k = code_atoms k.
Proof. induction k as [|o k IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma kfv_cons : forall o k, kfv (o :: k) = opf o (kfv k).
Proof. reflexivity. Qed.

Lemma code_atoms_cons : forall o k, code_atoms (o :: k) = opa o ++ code_atoms k.
Proof. reflexivity. Qed.

Lemma kfv_pushret : forall k1 k, kfv (OPpushretaddr k1 :: k) = kfv k1 ++ kfv k.
Proof. intros. cbn [kfv opf]. rewrite kfv_KL. reflexivity. Qed.

Lemma atoms_pushret : forall k1 k, code_atoms (OPpushretaddr k1 :: k) = code_atoms k1 ++ code_atoms k.
Proof. intros. rewrite code_atoms_cons. cbn [opa]. rewrite atoms_KA. reflexivity. Qed.

Lemma kfv_switch : forall ci pars pr brs bk k,
  kfv (OPswitch ci pars pr brs bk :: k) = fvs 0 (switch_code ci pars pr brs) ++ kfv bk ++ kfv k.
Proof. intros. cbn [kfv opf]. rewrite kfv_KL. reflexivity. Qed.

Lemma atoms_switch : forall ci pars pr brs bk k,
  code_atoms (OPswitch ci pars pr brs bk :: k) = (atoms_of (switch_code ci pars pr brs) ++ code_atoms bk) ++ code_atoms k.
Proof. intros. rewrite code_atoms_cons. cbn [opa]. rewrite atoms_KA. reflexivity. Qed.

(** The operations that bind nothing: the tail's entries are the whole's. *)
Definition nobind (o : iop) : Prop :=
  match o with OPletbind _ _ | OPunbind _ | OPgrab _ _ | OPbindfields _ _ _ => False | _ => True end.

Lemma kfv_tail : forall o k, nobind o -> incl (kfv k) (kfv (o :: k)).
Proof.
  intros o k N i Hi. destruct o; cbn [kfv opf] in *; try contradiction;
    rewrite ?in_app_iff; auto. right; exact Hi.
Qed.

Lemma atoms_tail : forall o k, incl (code_atoms k) (code_atoms (o :: k)).
Proof. intros o k g Hg. rewrite code_atoms_cons. apply in_or_app. right. exact Hg. Qed.

Lemma args_code_head : forall l k, l <> nil -> exists x k', args_code l k = OPeval x :: k'.
Proof.
  induction l as [|x l IH]; intros k N; [congruence|].
  destruct l as [|y l]; [cbn; eauto|].
  change (args_code (x :: y :: l) k) with (args_code (y :: l) (OPpusharg :: OPeval x :: k)).
  apply IH. discriminate.
Qed.

Lemma spine_nonempty : forall f a, snd (spine (Iapp f a)) <> [].
Proof. intros f a. unfold spine. cbn. apply spine_acc_nonempty. discriminate. Qed.

Lemma expand_head : forall mr u k, reads_accu (expand mr u k) = false /\ forall k', expand mr u k <> OPupdate :: k'.
Proof.
  intros mr u k.
  assert (G : forall l k0, l <> nil -> reads_accu (args_code l k0) = false /\
                              forall k', args_code l k0 <> OPupdate :: k').
  { intros l k0 N. destruct (args_code_head l k0 N) as (x & k1 & ->). split; [reflexivity|discriminate]. }
  destruct u; cbn [expand]; try (split; [reflexivity|discriminate]).
  - (* Iapp *)
    pose proof (spine_nonempty u1 u2) as Hn.
    destruct (spine (Iapp u1 u2)) as [hd args] eqn:Es. cbn [snd] in Hn.
    assert (App : forall hh, reads_accu (app_code hh args k) = false /\ forall k', app_code hh args k <> OPupdate :: k').
    { intros hh. unfold app_code. destruct (il_tailcall k); [apply G; exact Hn|].
      destruct (Nat.leb _ 4); [apply G; exact Hn|]. split; [cbn; apply G; exact Hn|discriminate]. }
    destruct hd; try apply App.
    destruct (Nat.eqb _ _); [|apply App]. unfold block_code.
    destruct (skipn _ args); [split; [reflexivity|discriminate]|apply G; discriminate].
  - destruct (Nat.eqb _ 0); split; (reflexivity || discriminate).
  - destruct (il_tailcall k); split; (reflexivity || discriminate).
Qed.

Lemma In_flat_map_fvs : forall l a i, In a l -> In i (fvs 0 a) -> In i (flat_map (fvs 0) l).
Proof. intros l a i Ia Ii. apply in_flat_map. eauto. Qed.

Lemma kfv_args_code : forall l X, incl (kfv (args_code l X)) (flat_map (fvs 0) l ++ kfv X).
Proof.
  induction l as [|a l IH]; intros X; [apply incl_refl|].
  cbn [args_code]. destruct l as [|b l'].
  - cbn [kfv opf flat_map]. rewrite app_nil_r. apply incl_refl.
  - eapply incl_tran; [apply IH|]. intros i Hi. rewrite in_app_iff in Hi.
    change (flat_map (fvs 0) (a :: b :: l')) with (fvs 0 a ++ flat_map (fvs 0) (b :: l')).
    rewrite !in_app_iff. destruct Hi as [Hi|Hi]; [tauto|].
    change (kfv (OPpusharg :: OPeval a :: X)) with (fvs 0 a ++ kfv X) in Hi. rewrite in_app_iff in Hi. tauto.
Qed.

Lemma atoms_args_code : forall l X, incl (code_atoms (args_code l X)) (flat_map atoms_of l ++ code_atoms X).
Proof.
  induction l as [|a l IH]; intros X; [apply incl_refl|].
  cbn [args_code]. destruct l as [|b l'].
  - rewrite code_atoms_cons. cbn [opa flat_map]. rewrite app_nil_r. apply incl_refl.
  - eapply incl_tran; [apply IH|]. intros i Hi. rewrite in_app_iff in Hi.
    change (flat_map atoms_of (a :: b :: l')) with (atoms_of a ++ flat_map atoms_of (b :: l')).
    rewrite !in_app_iff. destruct Hi as [Hi|Hi]; [tauto|].
    rewrite !code_atoms_cons in Hi. cbn [opa app] in Hi. rewrite !in_app_iff in Hi. tauto.
Qed.

Lemma spine_acc_parts : forall t acc hd args, spine_acc t acc = (hd, args) ->
  (forall i, In i (fvs 0 hd) \/ In i (flat_map (fvs 0) args) -> In i (fvs 0 t) \/ In i (flat_map (fvs 0) acc)) /\
  (forall g, In g (atoms_of hd) \/ In g (flat_map atoms_of args) -> In g (atoms_of t) \/ In g (flat_map atoms_of acc)).
Proof.
  induction t; intros acc hd args E; cbn in E;
    try (injection E as <- <-; split; intros; tauto).
  destruct (IHt1 _ _ _ E) as (H1 & H2). split.
  - intros i Hi. destruct (H1 i Hi) as [H|H]; [left; cbn; apply in_app_iff; left; exact H|].
    cbn in H. rewrite in_app_iff in H. destruct H as [H|H]; [left; cbn; apply in_app_iff; right; exact H|right; exact H].
  - intros g Hg. destruct (H2 g Hg) as [H|H]; [left; cbn; apply in_app_iff; left; exact H|].
    cbn in H. rewrite in_app_iff in H. destruct H as [H|H]; [left; cbn; apply in_app_iff; right; exact H|right; exact H].
Qed.

Lemma spine_parts : forall t hd args, spine t = (hd, args) ->
  (forall i, In i (fvs 0 hd) \/ In i (flat_map (fvs 0) args) -> In i (fvs 0 t)) /\
  (forall g, In g (atoms_of hd) \/ In g (flat_map atoms_of args) -> In g (atoms_of t)).
Proof.
  intros t hd args E. destruct (spine_acc_parts t [] hd args E) as (H1 & H2).
  split; [intros i Hi; destruct (H1 i Hi) as [H|[]]; exact H|intros g Hg; destruct (H2 g Hg) as [H|[]]; exact H].
Qed.

Lemma In_firstn' : forall (A : Type) n (l : list A) x, In x (firstn n l) -> In x l.
Proof. intros A n l x I. rewrite <- (firstn_skipn n l). apply in_or_app. left; exact I. Qed.

Lemma In_skipn' : forall (A : Type) n (l : list A) x, In x (skipn n l) -> In x l.
Proof. intros A n l x I. rewrite <- (firstn_skipn n l). apply in_or_app. right; exact I. Qed.

Lemma In_flat_map_sub : forall (A B : Type) (f : A -> list B) l1 l2 y, incl l1 l2 -> In y (flat_map f l1) -> In y (flat_map f l2).
Proof. intros A B f l1 l2 y I H. apply in_flat_map in H as (x & Hx & Hy). apply in_flat_map. eauto. Qed.

Lemma kfv_expand : forall mr u k, incl (kfv (expand mr u k)) (fvs 0 u ++ kfv k) /\
                                   incl (code_atoms (expand mr u k)) (atoms_of u ++ code_atoms k).
Proof.
  intros mr u k. split; intros i Hi; apply in_app_iff.
  - destruct u; cbn [expand] in Hi.
    + cbn [kfv opf] in Hi. destruct Hi as [<-|Hi]; [left; cbn; rewrite Nat.sub_0_r; left; reflexivity|right; exact Hi].
    + right. exact Hi.
    + cbn [kfv opf fvs] in Hi. rewrite !in_app_iff in Hi. cbn [fvs]. rewrite !in_app_iff. tauto.
    + cbn [kfv opf] in Hi. rewrite !in_app_iff in Hi. tauto.
    + cbn [kfv opf] in Hi. rewrite !in_app_iff, In_unshift, in_app_iff, in_map_iff in Hi.
      cbn [fvs]. rewrite !in_app_iff. destruct Hi as [Hi|[Hi|[Hi|(i0 & E & Hi)]]].
      * left; left; exact Hi.
      * left; right; left; exact Hi.
      * left; right; right. apply (fvs_shift u3 0 1 i). rewrite Nat.add_comm. exact Hi.
      * right. replace i with i0 by lia. exact Hi.
    + destruct (spine (Iapp u1 u2)) as [hd args] eqn:Es.
      destruct (spine_parts _ _ _ Es) as (Hp & _).
      assert (App : In i (kfv (app_code hd args k)) -> In i (fvs 0 (Iapp u1 u2)) \/ In i (kfv k)).
      { intros H. unfold app_code in H.
        assert (G : forall X, (forall i, In i (kfv X) -> In i (fvs 0 hd) \/ In i (kfv k)) ->
                  In i (kfv (args_code args X)) -> In i (fvs 0 (Iapp u1 u2)) \/ In i (kfv k)).
        { intros X HX H'. apply kfv_args_code in H'. apply in_app_iff in H' as [H'|H'].
          - left. apply Hp. right. exact H'.
          - destruct (HX i H') as [H''|H'']; [left; apply Hp; left; exact H''|right; exact H'']. }
        destruct (il_tailcall k); [|destruct (Nat.leb _ 4)].
        - refine (G _ _ H). intros i0 H0. cbn [kfv opf] in H0. rewrite ?app_nil_r, ?in_app_iff in H0. tauto.
        - refine (G _ _ H). intros i0 H0. cbn [kfv opf] in H0. rewrite ?app_nil_r, ?in_app_iff in H0. tauto.
        - rewrite kfv_pushret, in_app_iff in H. destruct H as [H|H]; [right; exact H|].
          refine (G _ _ H). intros i0 H0. cbn [kfv opf] in H0. rewrite ?app_nil_r, ?in_app_iff in H0. tauto. }
      destruct hd; try exact (App Hi).
      destruct (Nat.eqb _ _); [|exact (App Hi)]. unfold block_code in Hi.
      destruct (skipn _ args) eqn:Esk.
      * cbn [kfv opf] in Hi. rewrite in_app_iff in Hi. destruct Hi as [Hi|Hi]; [left|right; exact Hi].
        apply Hp. right. eapply In_flat_map_sub; [|exact Hi]. intros x Ix; exact (In_firstn' _ _ _ _ Ix).
      * rewrite <- Esk in Hi. apply kfv_args_code in Hi. rewrite in_app_iff in Hi.
        destruct Hi as [Hi|Hi]; [left; apply Hp; right; eapply In_flat_map_sub; [|exact Hi]; intros x Ix; exact (In_skipn' _ _ _ _ Ix)|].
        cbn [kfv opf] in Hi. rewrite in_app_iff in Hi. destruct Hi as [Hi|Hi]; [left|right; exact Hi].
        apply Hp. right. eapply In_flat_map_sub; [|exact Hi]. intros x Ix; exact (In_firstn' _ _ _ _ Ix).
    + destruct (Nat.eqb _ 0); right; exact Hi.
    + assert (Hc : forall i, In i (fvs 0 (switch_code c l u1 l0)) -> In i (fvs 0 (Icase c l u1 u2 l0))).
      { intros i0 H0. unfold switch_code in H0. cbn [fvs app] in H0 |- *. rewrite !in_app_iff in *. tauto. }
      assert (Hs : forall i, In i (fvs 0 u2) -> In i (fvs 0 (Icase c l u1 u2 l0))).
      { intros i0 H0. cbn [fvs]. rewrite !in_app_iff. tauto. }
      destruct (il_tailcall k); cbn [kfv opf] in Hi; rewrite ?kfv_KL in Hi; cbn [kfv opf app] in Hi;
        rewrite ?kfv_KL in Hi; repeat rewrite in_app_iff in Hi;
        repeat match goal with H : _ \/ _ |- _ => destruct H as [Hi|Hi] end;
        first [left; exact (Hs _ Hi) | left; exact (Hc _ Hi) | right; exact Hi | destruct Hi].
    + cbn [kfv opf] in Hi. rewrite in_app_iff in Hi. tauto.
    + cbn [kfv opf] in Hi. rewrite in_app_iff in Hi. tauto.
    + cbn [kfv opf] in Hi. rewrite in_app_iff in Hi. tauto.
    + cbn [kfv opf] in Hi. rewrite in_app_iff in Hi. tauto.
  - destruct u; cbn [expand] in Hi.
    6: { destruct (spine (Iapp u1 u2)) as [hd args] eqn:Es.
      destruct (spine_parts _ _ _ Es) as (_ & Hp).
      assert (App : In i (code_atoms (app_code hd args k)) -> In i (atoms_of (Iapp u1 u2)) \/ In i (code_atoms k)).
      { intros H. unfold app_code in H.
        assert (G : forall X, (forall i, In i (code_atoms X) -> In i (atoms_of hd) \/ In i (code_atoms k)) ->
                  In i (code_atoms (args_code args X)) -> In i (atoms_of (Iapp u1 u2)) \/ In i (code_atoms k)).
        { intros X HX H'. apply atoms_args_code in H'. apply in_app_iff in H' as [H'|H'].
          - left. apply Hp. right. exact H'.
          - destruct (HX i H') as [H''|H'']; [left; apply Hp; left; exact H''|right; exact H'']. }
        destruct (il_tailcall k); [|destruct (Nat.leb _ 4)].
        - refine (G _ _ H). intros i0 H0. rewrite !code_atoms_cons in H0. cbn [opa app code_atoms flat_map] in H0.
          rewrite ?app_nil_r, ?in_app_iff in H0. tauto.
        - refine (G _ _ H). intros i0 H0. rewrite !code_atoms_cons in H0. cbn [opa app] in H0.
          rewrite ?app_nil_r, ?in_app_iff in H0. tauto.
        - rewrite atoms_pushret, in_app_iff in H. destruct H as [H|H]; [right; exact H|].
          refine (G _ _ H). intros i0 H0. rewrite !code_atoms_cons in H0. cbn [opa app code_atoms flat_map] in H0.
          rewrite ?app_nil_r, ?in_app_iff in H0. tauto. }
      destruct hd; try exact (App Hi).
      destruct (Nat.eqb _ _); [|exact (App Hi)]. unfold block_code in Hi.
      destruct (skipn _ args) eqn:Esk.
      * rewrite code_atoms_cons in Hi. cbn [opa] in Hi. rewrite in_app_iff in Hi. destruct Hi as [Hi|Hi]; [left|right; exact Hi].
        apply Hp. right. eapply In_flat_map_sub; [|exact Hi]. intros x Ix; exact (In_firstn' _ _ _ _ Ix).
      * rewrite <- Esk in Hi. apply atoms_args_code in Hi. rewrite in_app_iff in Hi.
        destruct Hi as [Hi|Hi]; [left; apply Hp; right; eapply In_flat_map_sub; [|exact Hi]; intros x Ix; exact (In_skipn' _ _ _ _ Ix)|].
        rewrite code_atoms_cons in Hi. cbn [opa] in Hi. rewrite in_app_iff in Hi. destruct Hi as [Hi|Hi]; [left|right; exact Hi].
        apply Hp. right. eapply In_flat_map_sub; [|exact Hi]. intros x Ix; exact (In_firstn' _ _ _ _ Ix). }
    7: { destruct (il_tailcall k); [rewrite code_atoms_cons, atoms_switch in Hi|rewrite code_atoms_cons, atoms_pushret, atoms_switch in Hi];
         unfold switch_code in Hi; cbn [opa atoms_of code_atoms flat_map app] in Hi |- *;
         repeat rewrite in_app_iff in *; cbn [In] in *; tauto. }
    6: { destruct (Nat.eqb _ 0); rewrite code_atoms_cons in Hi; cbn [opa app] in Hi; right; exact Hi. }
    all: rewrite ?code_atoms_cons in Hi; cbn [opa atoms_of app] in Hi |- *; repeat rewrite in_app_iff in *; cbn [In] in *; tauto.
Qed.

(** * Proofs of [ILAcyc] — part 2: good heaps, covered values, assembling [ainv] *)

(** ** A heap grown from [h] by allocations that keep the heap invariants *)

Record hgood (c : ilconfig) (h h' : ilheap) : Prop := {
  hg_sub   : hsub h h' ;
  hg_fresh : hfresh h' ;
  hg_alloc : heap_alloc h' ;
  hg_acyc  : acyc h' ;
  hg_fo    : fo h' ;
  hg_glob  : glob_heap c h'
}.

Section Good.
Variable c : ilconfig.

Lemma hgood_refl : forall h, hfresh h -> heap_alloc h -> acyc h -> fo h -> glob_heap c h -> hgood c h h.
Proof. intros; constructor; auto using hsub_refl. Qed.

Lemma hgood_alloc : forall h h1 o l h2, hgood c h h1 -> Forall (valloc h1) (ovals o) ->
  ih_alloc h1 o = (l, h2) -> hgood c h h2.
Proof.
  intros h h1 o l h2 [Hs Hf Hh Ha Ho Hg] Vo E.
  destruct (ih_alloc_spec _ _ _ _ Hf E) as (G1 & G0 & Go & Hf2 & El & _).
  assert (S12 : hsub h1 h2) by exact (ih_alloc_hsub _ _ _ _ Hf E).
  rewrite Forall_forall in Vo.
  assert (Vl : forall u, In u (lvals o) -> valloc h1 u) by (intros u Iu; apply Vo, lvals_sub, Iu).
  constructor.
  - exact (hsub_trans _ _ _ Hs S12).
  - exact Hf2.
  - intros l0 o0 v G I. apply (valloc_ext h1 h2 S12). destruct (Pos.eq_dec l0 l) as [->|Hne].
    + rewrite G1 in G. injection G as <-. apply Vo; exact I.
    + rewrite Go in G by exact Hne. eapply Hh; eauto.
  - intros x tg ov p rho G u I R. destruct (Pos.eq_dec x l) as [->|Hne].
    + rewrite G1 in G. injection G as ->. pose proof (Vl u I) as Vu.
      apply (reach_ext_old h1 h2 S12 Hh) in R; [|exact Vu]. exact (reach_valloc h1 u l Hh Vu R G0).
    + rewrite Go in G by exact Hne. pose proof (heap_alloc_l h1 _ _ _ Hh G I) as Vu.
      apply (reach_ext_old h1 h2 S12 Hh) in R; [|exact Vu]. exact (Ha x tg ov p rho G u I R).
  - intros l0 o0 v l' G I E'. destruct (Pos.eq_dec l0 l) as [->|Hne].
    + rewrite G1 in G. injection G as <-. left. pose proof (Vl v I l' E') as A.
      destruct (ih_get h1 l') as [o'|] eqn:G'; [|congruence]. rewrite El. exact (hfresh_lt h1 l' o' Hf G').
    + rewrite Go in G by exact Hne. exact (Ho l0 o0 v l' G I E').
  - intros g x Gs. apply (obj_below_ext c h1 h2 _ _ S12 Hh). exact (Hg g x Gs).
Qed.


(** ** Covered values: reach no update-frame thunk the old roots [A] do not
    reach, and are below [m] whenever [A] is and the code [C] mentions
    atoms [< m] *)

Definition cv (h : ilheap) (A : list ilvalue) (C : list nat) (U : list iloc) (h' : ilheap) (v : ilvalue) : Prop :=
  valloc h' v /\ covr h A U h' v /\ covb c h A C h' v.

Lemma cv_self : forall h h' A C U v, hgood c h h' -> heap_alloc h -> In v A -> valloc h v -> cv h A C U h' v.
Proof.
  intros h h' A C U v G Hh I V. split; [exact (valloc_ext h h' (hg_sub _ _ _ G) v V)|]. split.
  - intros x Ix R. exists v. split; [exact I|]. exact (reach_ext_old h h' (hg_sub _ _ _ G) Hh v x V R).
  - intros m FA FC. apply (below_ext c h h'); [exact (hg_sub _ _ _ G)|exact Hh|exact V|].
    rewrite Forall_forall in FA. exact (FA v I).
Qed.

Lemma cv_lift : forall h h1 h2 A C U v, hgood c h h1 -> hsub h1 h2 -> cv h A C U h1 v -> cv h A C U h2 v.
Proof.
  intros h h1 h2 A C U v G S (V & R & B). split; [exact (valloc_ext h1 h2 S v V)|]. split.
  - intros x Ix Rx. apply (R x Ix). exact (reach_ext_old h1 h2 S (hg_alloc _ _ _ G) v x V Rx).
  - intros m FA FC. apply (below_ext c h1 h2); [exact S|exact (hg_alloc _ _ _ G)|exact V|exact (B m FA FC)].
Qed.

Lemma cv_reach : forall h h' A C U v u, valloc h' u -> (forall x, reach h' u x -> reach h' v x) ->
  cv h A C U h' v -> cv h A C U h' u.
Proof.
  intros h h' A C U v u Vu Ru (V & R & B). split; [exact Vu|]. split.
  - intros x Ix Rx. exact (R x Ix (Ru x Rx)).
  - intros m FA FC. exact (below_reach c h' m u v Ru (B m FA FC)).
Qed.

Lemma cv_field : forall h h' A C U v l o u, hgood c h h' -> vloc v = Some l -> ih_get h' l = Some o ->
  In u (lvals o) -> cv h A C U h' v -> cv h A C U h' u.
Proof.
  intros h h' A C U v l o u G E Go I C0. apply (cv_reach h h' A C U v u).
  - exact (heap_alloc_l h' _ _ _ (hg_alloc _ _ _ G) Go I).
  - intros x R. eapply reach_step; eauto.
  - exact C0.
Qed.

Lemma cv_deref : forall h h' A C U v o u, hgood c h h' -> deref h' v = Some o ->
  In u (lvals o) -> cv h A C U h' v -> cv h A C U h' u.
Proof.
  intros h h' A C U v o u G E I C0. destruct (deref_vloc h' v o E) as (l & El & Gl).
  exact (cv_field h h' A C U v l o u G El Gl I C0).
Qed.

Lemma cv_dummy : forall h h' A C U, cv h A C U h' Vdummy.
Proof.
  intros h h' A C U. split; [apply valloc_dummy|]. split.
  - intros x _ R. exfalso. exact (reach_dummy h' x R).
  - intros m _ _. apply below_dummy.
Qed.

Lemma cv_mono : forall h h' A A2 C C2 U U2 v, incl A A2 -> incl C C2 -> incl U2 U ->
  cv h A C U h' v -> cv h A2 C2 U2 h' v.
Proof.
  intros h h' A A2 C C2 U U2 v IA IC IU (V & R & B). split; [exact V|]. split.
  - intros x Ix Rx. destruct (R x (IU x Ix) Rx) as (a & Ia & Ra). exists a. split; [exact (IA a Ia)|exact Ra].
  - intros m FA FC. apply B.
    + rewrite Forall_forall in FA |- *. intros x Ix. exact (FA x (IA x Ix)).
    + rewrite Forall_forall in FC |- *. intros x Ix. exact (FC x (IC x Ix)).
Qed.

(** A fresh object whose live fields are covered and whose code mentions
    only atoms the old code does. *)
Lemma cv_new : forall h h1 A C U o l h2 v, hgood c h h1 -> (forall x, In x U -> ih_get h x <> None) ->
  Forall (valloc h1) (ovals o) -> (forall u, In u (lvals o) -> cv h A C U h1 u) ->
  cdom c h A C (obj_atoms o) -> ih_alloc h1 o = (l, h2) -> vloc v = Some l ->
  hgood c h h2 /\ cv h A C U h2 v.
Proof.
  intros h h1 A C U o l h2 v G HU Vo Cf Ca E Ev.
  pose proof (hgood_alloc h h1 o l h2 G Vo E) as G2.
  destruct (ih_alloc_spec _ _ _ _ (hg_fresh _ _ _ G) E) as (G1 & G0 & Go & _).
  assert (S12 : hsub h1 h2) by exact (ih_alloc_hsub _ _ _ _ (hg_fresh _ _ _ G) E).
  split; [exact G2|]. split; [|split].
  - intros l0 E0. assert (Ex : l0 = l) by congruence. subst l0. rewrite G1. discriminate.
  - intros x Ix R. inversion R as [v0 l1 E1|v0 l0 o0 u x0 E1 Gx I R1]; subst.
    + assert (Ex : x = l) by congruence. subst x. exfalso.
      apply (HU l Ix). destruct (ih_get h l) as [ox|] eqn:Gx; [|reflexivity].
      rewrite (hg_sub _ _ _ G _ _ Gx) in G0. discriminate.
    + assert (Ex : l0 = l) by congruence. subst l0. rewrite G1 in Gx. injection Gx as <-.
      destruct (Cf u I) as (Vu & Ru & _). apply (Ru x Ix). exact (reach_ext_old h1 h2 S12 (hg_alloc _ _ _ G) u x Vu R1).
  - intros m FA FC. apply (below_intro c h2 m v l o Ev G1).
    + exact (Ca m FA FC).
    + apply Forall_forall. intros u I. destruct (Cf u I) as (Vu & _ & Bu).
      exact (below_ext c h1 h2 m u S12 (hg_alloc _ _ _ G) Vu (Bu m FA FC)).
    + intros g Gs. exfalso. apply (glob_heap_alloc c h1 g l (hg_glob _ _ _ G) Gs). exact G0.
Qed.

(** ** The stack under a grown heap *)

Lemma stack_cov : forall h h' A C stk A' C', hgood c h h' -> heap_alloc h ->
  Forall (valloc h) (stack_vals stk) -> uok h A stk -> upd_below c h A C stk ->
  (forall v, In v A' -> cv h A C (upd_locs stk) h' v) -> cdom c h A C C' ->
  uok h' A' stk /\ upd_below c h' A' C' stk.
Proof.
  intros h h' A C stk A' C' G Hh Vs U B Cv Cd. rewrite Forall_forall in Vs. split.
  - apply (uok_gen h h' stk A A' U).
    + intros l _ T. exact (unev_ext h h' (hg_sub _ _ _ G) l T).
    + intros v x Iv _ R. left. exact (reach_ext_old h h' (hg_sub _ _ _ G) Hh v x (Vs v Iv) R).
    + intros v Iv. exact (proj1 (proj2 (Cv v Iv))).
  - apply (upd_below_gen c h h' stk A C A' C' B).
    + intros m l Il Ob. apply (obj_below_ext_back c h h' m l (hg_sub _ _ _ G) Hh); [|exact Ob].
      exact (Vs _ Il l eq_refl).
    + intros m v Iv Bv. exact (below_ext c h h' m v (hg_sub _ _ _ G) Hh (Vs v Iv) Bv).
    + intros m FA FC. split; [|exact (Cd m FA FC)].
      apply Forall_forall. intros v Iv. exact (proj2 (proj2 (Cv v Iv)) m FA FC).
Qed.

End Good.

(** ** Roots *)

Lemma roots_inv : forall s v, In v (roots s) ->
  (reads_accu (is_code s) = true /\ v = is_accu s) \/ v = is_fn s \/ In v (lenv (kfv (is_code s)) (is_env s)).
Proof.
  intros s v I. unfold roots in I. apply in_app_or in I as [I|[<-|I]]; auto.
  destruct (reads_accu (is_code s)) eqn:E; cbn in I; [destruct I as [<-|[]]; auto|destruct I].
Qed.

Lemma roots_fn : forall s, In (is_fn s) (roots s).
Proof. intros s. unfold roots. apply in_or_app. right. left. reflexivity. Qed.

Lemma roots_env : forall s v, In v (lenv (kfv (is_code s)) (is_env s)) -> In v (roots s).
Proof. intros s v I. unfold roots. apply in_or_app. right. right. exact I. Qed.

Lemma roots_accu : forall s, reads_accu (is_code s) = true -> In (is_accu s) (roots s).
Proof. intros s E. unfold roots. rewrite E. left. reflexivity. Qed.

Lemma ai_parts : forall c s, ainv c s ->
  valloc (is_heap s) (is_accu s) /\ valloc (is_heap s) (is_fn s) /\ Forall (valloc (is_heap s)) (is_env s) /\
  Forall (valloc (is_heap s)) (stack_vals (is_stack s)).
Proof.
  intros c s [_ V _ _ _ _ _ _]. unfold all_vals in V.
  inversion V as [|x y Va V1]; subst. inversion V1 as [|x y Vf V2]; subst.
  apply Forall_app in V2 as (Vr & Vs). auto.
Qed.

Lemma ai_roots_valloc : forall c s, ainv c s -> Forall (valloc (is_heap s)) (roots s).
Proof.
  intros c s AI. destruct (ai_parts c s AI) as (Va & Vf & Vr & _).
  apply Forall_forall. intros v Iv. apply roots_inv in Iv as [(_ & ->)|[->|Iv]]; auto.
  rewrite Forall_forall in Vr. exact (Vr v (lenv_sub _ _ _ Iv)).
Qed.

(** ** Prologues *)

Lemma fix_comps_length : forall l n, length (fix_comps l n) = n.
Proof. intros. unfold fix_comps. rewrite length_map, length_seq. reflexivity. Qed.

Lemma In_fix_comps : forall l n v, In v (fix_comps l n) -> exists j, v = Vfixc l j.
Proof. intros l n v I. unfold fix_comps in I. apply in_map_iff in I as (j & <- & _). eauto. Qed.

Lemma prologue_reach : forall h v code rho u x, prologue h v = Some (code, rho) -> In u (lenv (kfv code) rho) ->
  reach h u x -> reach h v x.
Proof.
  intros h v code rho u x P I R. unfold prologue in P.
  assert (Fx : forall l mfix rh d, ih_get h l = Some (Ofix mfix rh) -> In d mfix -> vloc v = Some l ->
            In u (lenv (kfv (OPgrabrec (fd_rarg d) (fd_body d) :: OPgrab (fd_body d) true ::
                               OPeval (nest_body (fd_body d)) :: OPreturn :: nil)) (fix_comps l (length mfix) ++ rh)) ->
            reach h v x).
  { intros l mfix rh d G Id Ev Iu. apply lenv_app in Iu as [Iu|Iu].
    - apply In_fix_comps in Iu as (j & ->). exact (fixc_reach _ _ _ _ R v Ev).
    - eapply reach_step; [exact Ev|exact G| |exact R]. cbn [lvals].
      apply In_lenv in Iu as (k & Hk & Ek). apply In_lenv. exists k. split; [|exact Ek].
      rewrite In_unshift, fix_comps_length in Hk.
      assert (Hb : In (k + length mfix) (fvs 0 (fd_body d))).
      { cbn [kfv opf] in Hk. rewrite !in_app_iff, In_unshift, in_app_iff in Hk. cbn [In] in Hk.
        destruct Hk as [Hk|[Hk|[Hk|[]]]]; [exact Hk|exact Hk|].
        apply fvs_nest_body. replace (nest_arity (fd_body d) + (k + length mfix)) with (k + length mfix + nest_arity (fd_body d)) by lia.
        exact Hk. }
      cbn [fvs]. apply in_flat_map. exists d. split; [exact Id|]. apply in_app_iff. right.
      match goal with |- In _ (fvs ?n _) => replace n with (0 + length mfix) by lia end.
      apply (fvs_shift _ 0 (length mfix) k). rewrite Nat.add_comm. exact Hb. }
  destruct v as [l|l i|]; [| |discriminate].
  - destruct (ih_get h l) as [o|] eqn:G; [|discriminate].
    destruct o as [t rh|f args sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|a args]; try discriminate;
      try (injection P as <- <-; rewrite lenv_nil in I; destruct I).
    injection P as <- <-. eapply reach_step; [reflexivity|exact G| |exact R]. cbn [lvals].
    apply In_lenv in I as (k & Hk & Ek). apply In_lenv. exists k. split; [|exact Ek].
    cbn [kfv opf] in Hk. rewrite !in_app_iff, In_unshift, in_app_iff in Hk. cbn [In] in Hk.
    destruct Hk as [Hk|[Hk|[]]]; [exact Hk|]. apply fvs_nest_body. rewrite Nat.add_comm. exact Hk.
  - destruct (ih_get h l) as [o|] eqn:G; [|discriminate].
    destruct o as [t rh|f args sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|a args]; try discriminate.
    destruct (nth_error mfix i) as [d|] eqn:Ei; [|discriminate]. injection P as <- <-.
    exact (Fx l mfix rh d G (nth_error_In _ _ Ei) eq_refl I).
Qed.

Lemma valloc_prologue : forall h v code rho, heap_alloc h -> valloc h v ->
  prologue h v = Some (code, rho) -> Forall (valloc h) rho.
Proof.
  intros h v code rho Hh Hv P. apply Forall_forall. intros u I. unfold prologue in P.
  destruct v as [l|l i|]; [| |discriminate].
  - destruct (ih_get h l) as [o|] eqn:G; [|discriminate].
    destruct o as [t rh|f args sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|a args]; try discriminate;
      injection P as <- <-; try destruct I. eapply Hh; eauto.
  - destruct (ih_get h l) as [o|] eqn:G; [|discriminate].
    destruct o as [t rh|f args sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|a args]; try discriminate.
    destruct (nth_error mfix i) as [d|]; [|discriminate]. injection P as <- <-.
    apply in_app_or in I as [I|I]; [|eapply Hh; eauto].
    apply In_fix_comps in I as (j & ->). intros l0 E; injection E as <-; congruence.
Qed.

Lemma prologue_atoms : forall h v code rho, prologue h v = Some (code, rho) ->
  exists l o, vloc v = Some l /\ ih_get h l = Some o /\ incl (code_atoms code) (obj_atoms o).
Proof.
  intros h v code rho P. unfold prologue in P.
  destruct v as [l|l i|]; [| |discriminate].
  - destruct (ih_get h l) as [o|] eqn:G; [|discriminate]. exists l, o. split; [reflexivity|]. split; [exact G|].
    destruct o as [t rh|f args sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|a args]; try discriminate;
      injection P as <- <-; try (intros g Hg; cbn in Hg; destruct Hg; fail).
    intros g Hg. cbn [code_atoms flat_map opa obj_atoms] in Hg |- *. rewrite !in_app_iff in Hg. cbn [In] in Hg.
    repeat match goal with H : _ \/ _ |- _ => destruct H as [Hg|Hg] end;
      first [exact Hg | exact (atoms_nest_body _ _ Hg) | destruct Hg].
  - destruct (ih_get h l) as [o|] eqn:G; [|discriminate]. exists l, o. split; [reflexivity|]. split; [exact G|].
    destruct o as [t rh|f args sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|a args]; try discriminate.
    destruct (nth_error mfix i) as [d|] eqn:Ei; [|discriminate]. injection P as <- <-.
    intros g Hg. cbn [code_atoms flat_map opa obj_atoms atoms_of] in Hg |- *. rewrite !in_app_iff in Hg. cbn [In] in Hg.
    apply in_flat_map. exists d. split; [exact (nth_error_In _ _ Ei)|]. apply in_app_iff. right.
    repeat match goal with H : _ \/ _ |- _ => destruct H as [Hg|Hg] end;
      first [exact Hg | exact (atoms_nest_body _ _ Hg) | destruct Hg].
Qed.

Lemma prologue_nonupd : forall h v code rho, prologue h v = Some (code, rho) ->
  (forall k, code <> OPupdate :: k) /\ (forall k, match code with _ :: tl => tl | nil => nil end <> OPupdate :: k).
Proof.
  intros h v code rho P. unfold prologue in P.
  destruct v as [l|l i|]; [| |discriminate]; destruct (ih_get h l) as [o|]; try discriminate.
  - destruct o; try discriminate; injection P as <- <-; split; intros k E; discriminate.
  - destruct o; try discriminate. destruct (nth_error _ i); [|discriminate].
    injection P as <- <-; split; intros k E; discriminate.
Qed.

(** * Proofs of [ILAcyc] — part 3: assembling [ainv] after a step *)

Section Assemble.
Variable c : ilconfig.

Lemma uok_same : forall h A A' stk, uok h A stk ->
  (forall v x, In v A' -> In x (upd_locs stk) -> reach h v x -> exists a, In a A /\ reach h a x) ->
  uok h A' stk.
Proof.
  intros h A A' stk U C. apply (uok_gen h h stk A A' U).
  - intros l _ T; exact T.
  - intros v x _ _ R. left; exact R.
  - intros v Iv x Ix R. exact (C v x Iv Ix R).
Qed.

Lemma upd_below_same : forall h A C A' C' stk, upd_below c h A C stk ->
  (forall m, Forall (below c h m) A -> Forall (fun g => g < m) C -> Forall (below c h m) A' /\ Forall (fun g => g < m) C') ->
  upd_below c h A' C' stk.
Proof.
  intros h A C A' C' stk B D. apply (upd_below_gen c h h stk A C A' C' B); auto.
Qed.

Lemma Forall_incl : forall (A : Type) (P : A -> Prop) l1 l2, incl l1 l2 -> Forall P l2 -> Forall P l1.
Proof. intros A P l1 l2 I F. rewrite Forall_forall in F |- *. intros x Ix. exact (F x (I x Ix)). Qed.

Lemma push_frame_ok : forall h A C stk code f e n, uok h A stk -> upd_below c h A C stk ->
  (forall k, code <> OPupdate :: k) -> incl (f :: lenv (kfv code) e) A -> incl (code_atoms code) C ->
  uok h A (Sframe code f e n :: stk) /\ upd_below c h A C (Sframe code f e n :: stk).
Proof.
  intros h A C stk code f e n U B N IA IC. split; cbn [uok upd_below]; split.
  - intros E. exfalso. exact (N nil E).
  - apply (uok_same h A); [exact U|]. intros v x Iv _ R. exists v. split; [|exact R].
    destruct Iv as [<-|Iv]; [apply IA; left; reflexivity|].
    apply in_app_or in Iv as [Iv|Iv]; [apply IA; right; exact Iv|exact Iv].
  - intros E. exfalso. exact (N nil E).
  - apply (upd_below_same h A C); [exact B|]. intros m FA FC. split.
    + apply Forall_forall. intros x Ix. rewrite Forall_forall in FA. apply FA.
      destruct Ix as [<-|Ix]; [apply IA; left; reflexivity|].
      apply in_app_or in Ix as [Ix|Ix]; [apply IA; right; exact Ix|exact Ix].
    + apply Forall_app. split; [exact (Forall_incl _ _ _ _ IC FC)|exact FC].
Qed.

(** The general assembly: a new heap [h'] grown from [h], new values [vs']
    pushed on the old stack [stk0], every new root covered. *)
Lemma ai_top : forall h A C stk0 h' code' a' fn' rho' vs' ea',
  heap_alloc h -> hgood c h h' -> Forall (valloc h) (stack_vals stk0) ->
  uok h A stk0 -> upd_below c h A C stk0 ->
  Forall (valloc h') (a' :: fn' :: rho' ++ vs') ->
  (forall v, In v (rev vs' ++ roots (mkistate code' a' fn' rho' (map Sarg vs' ++ stk0) ea' h')) ->
     cv c h A C (upd_locs stk0) h' v) ->
  cdom c h A C (code_atoms code') ->
  (forall k l, code' = OPupdate :: k -> fn' = Vblk l ->
     is_unev_at h' l /\ ~ reach h' a' l /\ forall m, obj_below c h' m l -> below c h' m a') ->
  ainv c (mkistate code' a' fn' rho' (map Sarg vs' ++ stk0) ea' h').
Proof.
  intros h A C stk0 h' code' a' fn' rho' vs' ea' Hh G Vs U B V Cv Cd Hu.
  destruct (stack_cov c h h' A C stk0 _ (code_atoms code') G Hh Vs U B Cv Cd) as (U' & B').
  constructor; cbn [is_heap is_stack is_code is_fn is_accu is_env].
  - exact (hg_alloc _ _ _ G).
  - unfold all_vals. cbn [is_accu is_fn is_env is_stack]. rewrite stack_vals_args.
    inversion V as [|x y Va V1]; subst. inversion V1 as [|x y Vf V2]; subst.
    apply Forall_app in V2 as (Vr & Vv).
    constructor; [exact Va|]. constructor; [exact Vf|]. apply Forall_app. split; [exact Vr|].
    apply Forall_app. split; [exact Vv|]. eapply Forall_impl; [|exact Vs]. exact (valloc_ext h h' (hg_sub _ _ _ G)).
  - exact (hg_acyc _ _ _ G).
  - exact (hg_fo _ _ _ G).
  - exact (hg_glob _ _ _ G).
  - apply uok_args. exact U'.
  - apply upd_below_args. exact B'.
  - exact Hu.
Qed.

(** Popping into the frame below the arguments [vs]. *)
Lemma ai_pop : forall s vs code f e n tl h' a',
  ainv c s -> is_stack s = map Sarg vs ++ Sframe code f e n :: tl ->
  hgood c (is_heap s) h' -> (forall k, code = OPupdate :: k -> k = nil) ->
  cv c (is_heap s) (rev vs ++ roots s) (code_atoms (is_code s)) (upd_locs (Sframe code f e n :: tl)) h' a' ->
  ainv c (mkistate code a' f e tl n h').
Proof.
  intros s vs code f e n tl h' a' AI Es G Hc Ca.
  pose proof (ai_parts c s AI) as (_ & _ & _ & Vs). rewrite Es, stack_vals_args, stack_vals_frame in Vs.
  apply Forall_app in Vs as (_ & Vs). inversion Vs as [|x y Vf Vs1]; subst. apply Forall_app in Vs1 as (Ve & Vtl).
  destruct AI as [Hh _ _ _ _ U B _]. rewrite Es in U, B.
  apply uok_args in U. apply upd_below_args in B. cbn [uok upd_below] in U, B.
  destruct U as (FC & U). destruct B as (FB & B).
  set (h := is_heap s) in *. set (R := rev vs ++ roots s) in *.
  set (A := f :: lenv (kfv code) e ++ R). set (C := code_atoms code ++ code_atoms (is_code s)).
  change (mkistate code a' f e tl n h') with (mkistate code a' f e (map Sarg [] ++ tl) n h').
  apply (ai_top h A C tl h' code a' f e [] n Hh G Vtl U B).
  - destruct Ca as (Va & _). constructor; [exact Va|]. constructor; [exact (valloc_ext h h' (hg_sub _ _ _ G) f Vf)|].
    rewrite app_nil_r. eapply Forall_impl; [|exact Ve]. exact (valloc_ext h h' (hg_sub _ _ _ G)).
  - intros v Iv. cbn [rev app] in Iv. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
    destruct Iv as [(_ & ->)|[->|Iv]].
    + eapply cv_mono; [| |intros x Ix; exact (upd_locs_frame code f e n tl x Ix)|exact Ca].
      * intros x Ix. right. apply in_or_app. right. exact Ix.
      * intros x Ix. apply in_or_app. right. exact Ix.
    + apply cv_self; [exact G|exact Hh|left; reflexivity|exact Vf].
    + apply cv_self; [exact G|exact Hh|right; apply in_or_app; left; exact Iv|].
      rewrite Forall_forall in Ve. exact (Ve v (lenv_sub _ _ _ Iv)).
  - intros m FA FC0. apply Forall_app in FC0 as (FC1 & _). exact FC1.
  - intros k l Ek El. pose proof (Hc k Ek) as ->. subst code f.
    destruct (FC eq_refl l eq_refl) as (T & N).
    destruct Ca as (Va & Ra & Ba).
    split; [exact (unev_ext h h' (hg_sub _ _ _ G) l T)|]. split.
    + intros Rl. destruct (Ra l (or_introl eq_refl) Rl) as (x & Ix & Rx). exact (N x Ix Rx).
    + intros m Ob. assert (Ob' : obj_below c h m l).
      { apply (obj_below_ext_back c h h' m l (hg_sub _ _ _ G) Hh); [|exact Ob].
        destruct T as (tg & p & rho & Gt). congruence. }
      destruct (FB eq_refl l m eq_refl Ob') as (FA & FC'). exact (Ba m FA FC').
Qed.

(** Entering a value on the stack [map Sarg vs' ++ stk0]. *)
Lemma ai_enter : forall h A C vs' stk0 v ea' s',
  hgood c h h -> Forall (valloc h) (stack_vals stk0) -> uok h A stk0 -> upd_below c h A C stk0 ->
  cv c h A C (upd_locs stk0) h v -> (forall u, In u vs' -> cv c h A C (upd_locs stk0) h u) ->
  ienter v (map Sarg vs' ++ stk0) ea' h = Some (IRunning s') -> ainv c s'.
Proof.
  intros h A C vs' stk0 v ea' s' G Vs U B Cv Cvs E. unfold ienter in E.
  destruct (prologue h v) as [[code rho']|] eqn:P; [|discriminate]. injection E as <-.
  pose proof (hg_alloc _ _ _ G) as Hh.
  destruct Cv as (Vv & Rv & Bv).
  apply (ai_top h A C stk0 h code v v rho' vs' ea' Hh G Vs U B).
  - constructor; [exact Vv|]. constructor; [exact Vv|]. apply Forall_app. split.
    + exact (valloc_prologue h v code rho' Hh Vv P).
    + apply Forall_forall. intros u Iu. exact (proj1 (Cvs u Iu)).
  - intros u Iu. rewrite in_app_iff, In_rev' in Iu. destruct Iu as [Iu|Iu]; [exact (Cvs u Iu)|].
    apply roots_inv in Iu. cbn [is_code is_accu is_fn is_env] in Iu.
    destruct Iu as [(_ & ->)|[->|Iu]]; [exact (conj Vv (conj Rv Bv))|exact (conj Vv (conj Rv Bv))|].
    apply (cv_reach c h h A C (upd_locs stk0) v u).
    + rewrite Forall_forall in *. exact (proj1 (Forall_forall _ _) (valloc_prologue h v code rho' Hh Vv P) u (lenv_sub _ _ _ Iu)).
    + intros x Rx. exact (prologue_reach h v code rho' u x P Iu Rx).
    + exact (conj Vv (conj Rv Bv)).
  - intros m FA FC. destruct (prologue_atoms h v code rho' P) as (l & o & El & Gl & Il).
    pose proof (Bv m FA FC) as Bm. destruct (below_obj c h m v l o Bm (reach_here h v l El) Gl) as (Ao & _).
    exact (Forall_incl _ _ _ _ Il Ao).
  - intros k l Ek _. exfalso. exact (proj1 (prologue_nonupd h v code rho' P) k Ek).
Qed.

Lemma In_cons_iff : forall (A : Type) (a b : A) l, In a (b :: l) <-> b = a \/ In a l.
Proof. reflexivity. Qed.

Lemma kfv_force_code : forall p, kfv (OPeval p :: OPreturn :: nil) = fvs 0 p ++ [].
Proof. reflexivity. Qed.

(** Forcing [v] (a covered value) with the resume code [resume]. *)
Lemma ai_force : forall s vs stk0 v resume s',
  ainv c s -> hfresh (is_heap s) -> is_stack s = map Sarg vs ++ stk0 ->
  cv c (is_heap s) (rev vs ++ roots s) (code_atoms (is_code s)) (upd_locs stk0) (is_heap s) v ->
  (forall k, resume <> OPupdate :: k) -> incl (kfv resume) (kfv (is_code s)) ->
  incl (code_atoms resume) (code_atoms (is_code s)) ->
  il_force s v resume = Some (IRunning s') -> ainv c s'.
Proof.
  intros s vs stk0 v resume s' AI Hf Es Cv Nr Kr Ar E.
  pose proof (ai_parts c s AI) as (Va & Vfn & Vr & Vs). rewrite Es, stack_vals_args in Vs.
  apply Forall_app in Vs as (Vvs & Vs0).
  pose proof AI as [Hh V Ha Ho Hg U B Hu].
  rewrite Es in U, B. apply uok_args in U. apply upd_below_args in B.
  set (h := is_heap s) in *. set (R := rev vs ++ roots s) in *.
  assert (G : hgood c h h) by (apply hgood_refl; assumption).
  unfold il_force in E. fold h in E.
  destruct (il_read_through (il_rt_fuel h) h v) as [w|] eqn:Er; [|discriminate].
  assert (Cw : cv c h R (code_atoms (is_code s)) (upd_locs stk0) h w).
  { pose proof Cv as (Vv & _). apply (cv_reach c h h R _ _ v w); [exact (valloc_read_through h _ v w Hh Vv Er)| |exact Cv].
    intros x Rx. exact (read_through_reach h _ v w x Er Rx). }
  assert (VR : forall u, In u R -> valloc h u).
  { intros u Iu. unfold R in Iu. apply in_app_or in Iu as [Iu|Iu].
    - rewrite In_rev' in Iu. rewrite Forall_forall in Vvs. exact (Vvs u Iu).
    - pose proof (ai_roots_valloc c s AI) as VR. rewrite Forall_forall in VR. exact (VR u Iu). }
  assert (RvR : forall u, In u R -> cv c h R (code_atoms (is_code s)) (upd_locs stk0) h u).
  { intros u Iu. apply cv_self; [exact G|exact Hh|exact Iu|exact (VR u Iu)]. }
  assert (InR : forall u, In u (is_fn s :: lenv (kfv resume) (is_env s)) -> In u R).
  { intros u [<-|Iu]; apply in_or_app; right; [apply roots_fn|apply roots_env; exact (lenv_mono _ _ _ Kr _ Iu)]. }
  assert (Same : ainv c (mkistate resume w (is_fn s) (is_env s) (map Sarg vs ++ stk0) (is_ea s) h)).
  { apply (ai_top h R (code_atoms (is_code s)) stk0 h resume w (is_fn s) (is_env s) vs (is_ea s) Hh G Vs0 U B).
    - constructor; [exact (proj1 Cw)|]. constructor; [exact Vfn|]. apply Forall_app. split; [exact Vr|exact Vvs].
    - intros u Iu. apply in_app_or in Iu as [Iu|Iu].
      + apply RvR. apply in_or_app. left. exact Iu.
      + apply roots_inv in Iu. cbn [is_code is_accu is_fn is_env] in Iu. destruct Iu as [(_ & ->)|[->|Iu]].
        * exact Cw.
        * apply RvR, InR. left; reflexivity.
        * apply RvR, InR. right; exact Iu.
    - intros m _ FC. exact (Forall_incl _ _ _ _ Ar FC).
    - intros k l Ek. exfalso. exact (Nr k Ek). }
  destruct (deref h w) as [o|] eqn:Ed; [|injection E as <-; rewrite Es; exact Same].
  destruct o as [t rh|f args sk|mfix rh|tg [x|] p rho|r pars prho fs|na vA vB|a args];
    try (injection E as <-; rewrite Es; exact Same); [discriminate|].
  injection E as <-.
  destruct (deref_vloc h w _ Ed) as (l & El & Gl).
  assert (Vrho : Forall (valloc h) rho) by exact (valloc_deref h w _ Hh Ed).
  assert (Lv : forall u, In u (lenv (kfv (OPeval p :: OPreturn :: nil)) rho) -> In u (lvals (Othunk tg None p rho))).
  { intros u Iu. rewrite kfv_force_code, app_nil_r in Iu. exact Iu. }
  assert (Rs : forall u, In u (roots (mkistate (OPeval p :: OPreturn :: nil) w Vdummy rho
                 (Sframe [OPupdate] w [] 0 :: Sframe resume (is_fn s) (is_env s) (is_ea s) :: is_stack s) 0 h)) ->
                 u = Vdummy \/ In u (lvals (Othunk tg None p rho))).
  { intros u Iu. apply roots_inv in Iu. cbn [is_code is_accu is_fn is_env reads_accu] in Iu.
    destruct Iu as [(Ef & _)|[->|Iu]]; [discriminate|left; reflexivity|right; exact (Lv u Iu)]. }
  constructor; cbn [is_heap is_stack is_code is_fn is_accu is_env].
  - exact Hh.
  - unfold all_vals. cbn [is_accu is_fn is_env is_stack]. rewrite Es. unfold stack_vals. cbn [map concat slot_vals app].
    fold (stack_vals (map Sarg vs ++ stk0)). rewrite stack_vals_args.
    constructor; [exact (proj1 Cw)|]. constructor; [apply valloc_dummy|].
    apply Forall_app. split; [exact Vrho|]. constructor; [exact (proj1 Cw)|].
    constructor; [exact Vfn|]. apply Forall_app. split; [exact Vr|]. apply Forall_app. split; [exact Vvs|exact Vs0].
  - exact Ha.
  - exact Ho.
  - exact Hg.
  - cbn [uok]. split.
    + intros _ l0 El0. assert (l0 = l) by (subst w; cbn in El; congruence). subst l0.
      split; [exists tg, p, rho; exact Gl|].
      intros u Iu. destruct (Rs u Iu) as [->|Iu']; [apply reach_dummy|exact (Ha l tg None p rho Gl u Iu')].
    + split; [intros E0; exfalso; exact (Nr nil E0)|].
      rewrite Es. apply uok_args. apply (uok_same h R); [exact U|].
      intros u x Iu Ix Rx. repeat rewrite ?in_app_iff, ?In_cons_iff in Iu.
      destruct Iu as [Iu|[Eu|[Iu|[Eu|[Iu|Iu]]]]].
      * exists u. split; [apply in_or_app; left; exact Iu|exact Rx].
      * subst u. exists (is_fn s). split; [apply InR; left; reflexivity|exact Rx].
      * exists u. split; [apply InR; right; exact Iu|exact Rx].
      * subst u. exact (proj1 (proj2 Cw) x Ix Rx).
      * cbn [kfv opf] in Iu. rewrite lenv_nil in Iu. destruct Iu.
      * destruct (Rs u Iu) as [->|Iu']; [exfalso; exact (reach_dummy h x Rx)|].
        apply (proj1 (proj2 Cw) x Ix). exact (reach_step h w l _ u x El Gl Iu' Rx).
  - cbn [upd_below]. split.
    + intros _ l0 m El0 (o & Go & Ao & Lo). assert (l0 = l) by (subst w; cbn in El; congruence). subst l0.
      rewrite Gl in Go. injection Go as <-. split.
      * apply Forall_forall. intros u Iu. destruct (Rs u Iu) as [->|Iu']; [apply below_dummy|].
        rewrite Forall_forall in Lo. exact (Lo u Iu').
      * cbn [code_atoms flat_map opa app]. rewrite app_nil_r. exact Ao.
    + split; [intros E0; exfalso; exact (Nr nil E0)|].
      rewrite Es. apply upd_below_args. apply (upd_below_same h R (code_atoms (is_code s))); [exact B|].
      intros m FA FC. pose proof (proj2 (proj2 Cw) m FA FC) as Bw.
      destruct (below_obj c h m w l _ Bw (reach_here h w l El) Gl) as (Ao & Lo).
      split.
      * apply Forall_forall. intros u Iu. repeat rewrite ?in_app_iff, ?In_cons_iff in Iu. rewrite Forall_forall in FA.
        destruct Iu as [Iu|[Eu|[Iu|[Eu|[Iu|Iu]]]]].
        -- apply FA. apply in_or_app. left. exact Iu.
        -- subst u. apply FA, InR. left; reflexivity.
        -- apply FA, InR. right; exact Iu.
        -- subst u. exact Bw.
        -- cbn [kfv opf] in Iu. rewrite lenv_nil in Iu. destruct Iu.
        -- destruct (Rs u Iu) as [->|Iu']; [apply below_dummy|]. rewrite Forall_forall in Lo. exact (Lo u Iu').
      * apply Forall_app. split; [exact (Forall_incl _ _ _ _ Ar FC)|].
        cbn [code_atoms flat_map opa app]. rewrite app_nil_r. exact Ao.
  - intros k l0 Ek. discriminate.
Qed.

End Assemble.

(** * Proofs of [ILAcyc] — part 4: [UPDATE] *)

Section Upd.
Variable c : ilconfig.
Variables (h : ilheap) (z : iloc) (tg : option nat) (p : il) (e0 : list ilvalue) (a : ilvalue).
Hypothesis Hz : ih_get h z = Some (Othunk tg None p e0).
Hypothesis Hna : ~ reach h a z.
Hypothesis Hba : forall m, obj_below c h m z -> below c h m a.
Hypothesis Hh : heap_alloc h.
Hypothesis Va : valloc h a.
Let h' := ih_set h z (Othunk tg (Some a) p e0).

Lemma upd_get : forall l, ih_get h' l = if Pos.eq_dec l z then Some (Othunk tg (Some a) p e0) else ih_get h l.
Proof.
  intros l. unfold h'. destruct (Pos.eq_dec l z) as [->|Hne]; [apply ih_set_get_eq|apply ih_set_get_neq; exact Hne].
Qed.

Lemma upd_sub_lvals : forall l o, ih_get h l = Some o -> exists o', ih_get h' l = Some o' /\
  incl (lvals o) (lvals o') /\ obj_atoms o' = obj_atoms o.
Proof.
  intros l o G. rewrite upd_get. destruct (Pos.eq_dec l z) as [->|Hne].
  - rewrite Hz in G. injection G as <-. eexists. split; [reflexivity|]. split; [|reflexivity].
    intros u Iu. right. exact Iu.
  - exists o. split; [exact G|]. split; [apply incl_refl|reflexivity].
Qed.

Lemma upd_reach_mono : forall v x, reach h v x -> reach h' v x.
Proof.
  intros v x R. induction R as [v l E|v l0 o u x E G I R IH]; [apply reach_here; exact E|].
  destruct (upd_sub_lvals l0 o G) as (o' & G' & Il & _).
  eapply reach_step; [exact E|exact G'|exact (Il u I)|exact IH].
Qed.

Lemma upd_reach : forall v x, reach h' v x -> reach h v x \/ (reach h v z /\ reach h' a x).
Proof.
  intros v x H. induction H as [v l1 E|v l0 o u x E G I R IH]; [left; apply reach_here; exact E|].
  rewrite upd_get in G. destruct (Pos.eq_dec l0 z) as [->|Hne].
  - injection G as <-. cbn [lvals] in I. destruct I as [<-|I].
    + right. split; [apply reach_here; exact E|exact R].
    + destruct IH as [IH|(IH1 & IH2)].
      * left. eapply reach_step; [exact E|exact Hz|exact I|exact IH].
      * right. split; [apply reach_here; exact E|exact IH2].
  - destruct IH as [IH|(IH1 & IH2)].
    + left. eapply reach_step; eauto.
    + right. split; [eapply reach_step; eauto|exact IH2].
Qed.

Lemma upd_reach_a : forall x, reach h' a x -> reach h a x.
Proof. intros x R. destruct (upd_reach a x R) as [R'|(R' & _)]; [exact R'|contradiction]. Qed.

Lemma upd_reach' : forall v x, reach h' v x -> reach h v x \/ (reach h v z /\ reach h a x).
Proof.
  intros v x R. destruct (upd_reach v x R) as [R'|(R1 & R2)]; [left; exact R'|right].
  split; [exact R1|apply upd_reach_a; exact R2].
Qed.

Lemma upd_atoms : forall l o', ih_get h' l = Some o' -> exists o, ih_get h l = Some o /\ obj_atoms o' = obj_atoms o.
Proof.
  intros l o' G. rewrite upd_get in G. destruct (Pos.eq_dec l z) as [->|Hne].
  - injection G as <-. exists (Othunk tg None p e0). split; [exact Hz|reflexivity].
  - exists o'. split; [exact G|reflexivity].
Qed.

Lemma upd_valloc : forall v, valloc h v -> valloc h' v.
Proof.
  intros v V l E. rewrite upd_get. destruct (Pos.eq_dec l z); [discriminate|exact (V l E)].
Qed.

Lemma upd_below_tr : forall m v, below c h m v -> below c h' m v.
Proof.
  intros m v B y o' R G. destruct (upd_atoms y o' G) as (o & G0 & Eo). rewrite Eo.
  destruct (upd_reach' v y R) as [R'|(R1 & R2)].
  - exact (B y o R' G0).
  - pose proof (Hba m (below_obj_below c h m v z _ B R1 Hz)) as Bm. exact (Bm y o R2 G0).
Qed.

Lemma upd_below_back : forall m v, below c h' m v -> below c h m v.
Proof.
  intros m v B y o R G. destruct (upd_sub_lvals y o G) as (o' & G' & _ & Eo).
  rewrite <- Eo. exact (B y o' (upd_reach_mono v y R) G').
Qed.

Lemma upd_obj_below_back : forall m l, obj_below c h' m l -> obj_below c h m l.
Proof.
  intros m l (o' & G' & A & L). destruct (upd_atoms l o' G') as (o & G0 & Eo).
  exists o. split; [exact G0|]. split; [rewrite <- Eo; exact A|].
  destruct (upd_sub_lvals l o G0) as (o'' & G'' & Il & _). rewrite G' in G''. injection G'' as <-.
  apply Forall_forall. intros u Iu. apply upd_below_back. rewrite Forall_forall in L. exact (L u (Il u Iu)).
Qed.

Lemma upd_obj_below : forall m l, obj_below c h m l -> obj_below c h' m l.
Proof.
  intros m l Ob. pose proof Ob as (o & G & A & L). unfold obj_below. rewrite upd_get. destruct (Pos.eq_dec l z) as [->|Hne].
  - rewrite Hz in G. injection G as <-. eexists. split; [reflexivity|]. split; [exact A|].
    constructor; [exact (upd_below_tr m a (Hba m Ob))|]. cbn [lvals] in L.
    eapply Forall_impl; [|exact L]. exact (upd_below_tr m).
  - exists o. split; [exact G|]. split; [exact A|]. eapply Forall_impl; [|exact L]. exact (upd_below_tr m).
Qed.

Lemma upd_heap_alloc : heap_alloc h'.
Proof.
  intros l o v G I. apply upd_valloc. rewrite upd_get in G. destruct (Pos.eq_dec l z) as [->|Hne].
  - injection G as <-. cbn [ovals] in I. destruct I as [<-|I]; [exact Va|]. eapply Hh; [exact Hz|exact I].
  - eapply Hh; eauto.
Qed.

Lemma upd_acyc : acyc h -> acyc h'.
Proof.
  intros Ha l tg' ov' p' rho' G u I R. rewrite upd_get in G. destruct (Pos.eq_dec l z) as [->|Hne].
  - injection G as <- <- <- <-. cbn [lvals] in I. destruct I as [<-|I].
    + exact (Hna (upd_reach_a z R)).
    + destruct (upd_reach' u z R) as [R'|(R' & _)]; exact (Ha z tg None p e0 Hz u I R').
  - destruct (upd_reach' u l R) as [R'|(R1 & R2)].
    + exact (Ha l tg' ov' p' rho' G u I R').
    + apply Hna. exact (reach_obj h a l _ u z R2 G I R1).
Qed.

Lemma upd_fo : fo h -> fo h'.
Proof.
  intros Ho l o v l' G I E. rewrite upd_get in G. destruct (Pos.eq_dec l z) as [->|Hne].
  - injection G as <-. cbn [lvals] in I. destruct I as [<-|I].
    + right. eauto.
    + destruct (Ho z _ v l' Hz I E) as [L|(tg1 & p1 & rho1 & Eo)]; [left; exact L|discriminate].
  - exact (Ho l o v l' G I E).
Qed.

Lemma upd_glob : glob_heap c h -> glob_heap c h'.
Proof. intros Hg g l Gs. apply upd_obj_below. exact (Hg g l Gs). Qed.

End Upd.

Lemma reads_accu_update : forall k, reads_accu (OPupdate :: k) = true.
Proof. reflexivity. Qed.

Lemma ai_update : forall c k a z rho code f e n tl ea h tg ov p e0,
  ainv c (mkistate (OPupdate :: k) a (Vblk z) rho (Sframe code f e n :: tl) ea h) ->
  ih_get h z = Some (Othunk tg ov p e0) ->
  (forall k', code = OPupdate :: k' -> k' = nil) ->
  ainv c (mkistate code a f e tl n (ih_set h z (Othunk tg (Some a) p e0))).
Proof.
  intros c k a z rho code f e n tl ea h tg ov p e0 AI Gz Hc.
  pose proof (ai_parts c _ AI) as (Va & _ & _ & Vs). cbn [is_heap is_accu is_stack] in Va, Vs.
  rewrite stack_vals_frame in Vs. inversion Vs as [|x y Vf Vs1]; subst. apply Forall_app in Vs1 as (Ve & Vtl).
  destruct AI as [Hh _ Ha Ho Hg U B Hu]. cbn [is_heap is_stack is_code is_fn is_accu is_env] in *.
  destruct (Hu k z eq_refl eq_refl) as ((tg1 & p1 & rho1 & Gz1) & Hna & Hba).
  rewrite Gz in Gz1. injection Gz1 as <- -> <- <-.
  set (R := roots (mkistate (OPupdate :: k) a (Vblk z) rho (Sframe code f e n :: tl) ea h)) in *.
  assert (Ia : In a R) by (unfold R; apply (roots_accu (mkistate (OPupdate :: k) a (Vblk z) rho (Sframe code f e n :: tl) ea h)); reflexivity).
  assert (Iz : In (Vblk z) R) by (unfold R; apply (roots_fn (mkistate (OPupdate :: k) a (Vblk z) rho (Sframe code f e n :: tl) ea h))).
  cbn [uok upd_below] in U, B. destruct U as (FC & U). destruct B as (FB & B).
  set (A := f :: lenv (kfv code) e ++ R) in *.
  set (h' := ih_set h z (Othunk tg (Some a) p e0)).
  assert (IA : forall v, In v (roots (mkistate code a f e tl n h')) -> In v A).
  { intros v Iv. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
    destruct Iv as [(_ & ->)|[->|Iv]]; [right; apply in_or_app; right; exact Ia|left; reflexivity|].
    right. apply in_or_app. left. exact Iv. }
  assert (SV : forall v, valloc h v -> valloc h' v) by exact (upd_valloc h z tg p e0 a).
  constructor; cbn [is_heap is_stack is_code is_fn is_accu is_env].
  - exact (upd_heap_alloc h z tg p e0 a Gz Hh Va).
  - unfold all_vals. cbn [is_accu is_fn is_env is_stack].
    constructor; [exact (SV a Va)|]. constructor; [exact (SV f Vf)|].
    apply Forall_app. split; eapply Forall_impl; try exact SV; assumption.
  - exact (upd_acyc h z tg p e0 a Gz Hna Ha).
  - exact (upd_fo h z tg p e0 a Gz Ho).
  - exact (upd_glob c h z tg p e0 a Gz Hna Hba Hg).
  - apply (uok_gen h h' tl A _ U).
    + intros l Il T. assert (Hne : l <> z).
      { intros ->. exact (uok_not_reach h A tl z (Vblk z) U Il (or_intror (in_or_app _ _ _ (or_intror Iz)))
                     (reach_here h (Vblk z) z eq_refl)). }
      destruct T as (tg2 & p2 & rho2 & G2). exists tg2, p2, rho2. unfold h'. rewrite ih_set_get_neq by exact Hne. exact G2.
    + intros v x _ _ R0. destruct (upd_reach' h z tg p e0 a Gz Hna v x R0) as [R'|(_ & R')]; [left; exact R'|].
      right. exists a. split; [right; apply in_or_app; right; exact Ia|exact R'].
    + intros v Iv x _ R0. destruct (upd_reach' h z tg p e0 a Gz Hna v x R0) as [R'|(_ & R')].
      * exists v. split; [exact (IA v Iv)|exact R'].
      * exists a. split; [right; apply in_or_app; right; exact Ia|exact R'].
  - apply (upd_below_gen c h h' tl A (code_atoms code ++ code_atoms (OPupdate :: k)) _ _ B).
    + intros m l _ Ob. exact (upd_obj_below_back c h z tg p e0 a Gz m l Ob).
    + intros m v _ Bv. exact (upd_below_tr c h z tg p e0 a Gz Hna Hba m v Bv).
    + intros m FA FC0. split.
      * apply Forall_forall. intros v Iv. apply (upd_below_tr c h z tg p e0 a Gz Hna Hba m v).
        rewrite Forall_forall in FA. exact (FA v (IA v Iv)).
      * apply Forall_app in FC0. exact (proj1 FC0).
  - intros k' l Ek El. pose proof (Hc k' Ek) as ->. subst code f.
    destruct (FC eq_refl l eq_refl) as (T & N).
    assert (Hne : l <> z) by (intros ->; exact (N (Vblk z) Iz (reach_here h (Vblk z) z eq_refl))).
    split; [|split].
    + destruct T as (tg2 & p2 & rho2 & G2). exists tg2, p2, rho2. unfold h'. rewrite ih_set_get_neq by exact Hne. exact G2.
    + intros R0. exact (N a Ia (upd_reach_a h z tg p e0 a Gz Hna l R0)).
    + intros m Ob. apply (upd_below_tr c h z tg p e0 a Gz Hna Hba m a).
      destruct (FB eq_refl l m eq_refl (upd_obj_below_back c h z tg p e0 a Gz m l Ob)) as (FA & _).
      rewrite Forall_forall in FA. exact (FA a Ia).
Qed.

(** * Proofs of [ILAcyc] — part 5: shape facts from [inv]; globals; multiple allocations *)

(** ** Frames *)

Lemma wfc_nonupd : forall c n k, ~ wfc c n (OPupdate :: k).
Proof. intros c n k H. inversion H. Qed.

Lemma stack_ok_args : forall c h vs stk, stack_ok c h (map Sarg vs ++ stk) <-> stack_ok c h stk.
Proof. induction vs as [|v vs IH]; intros stk; [reflexivity|]. cbn. apply IH. Qed.

Lemma frame_upd : forall c h vs code f e n tl, stack_ok c h (map Sarg vs ++ Sframe code f e n :: tl) ->
  forall k, code = OPupdate :: k -> k = nil.
Proof.
  intros c h vs code f e n tl H. apply stack_ok_args in H. cbn in H.
  destruct H as [(Hw & _)|(-> & _)]; intros k E.
  - subst. exfalso. exact (wfc_nonupd _ _ _ Hw).
  - injection E; auto.
Qed.

(** ** The decoding's shape facts *)

Lemma argtail_head : forall pend fin, argtail pend fin = fin \/ exists a k, argtail pend fin = OPpusharg :: a :: k.
Proof. intros [|a pend] fin; [left; reflexivity|right; cbn; eauto]. Qed.

Lemma prologue_head : forall h v op k rho, prologue h v = Some (op :: k, rho) ->
  match op with OPgrab _ _ | OPrestart | OPaccumulate | OPgrabrec _ _ => True | _ => False end.
Proof.
  intros h v op k rho P. unfold prologue in P.
  destruct v as [l|l i|]; [| |discriminate]; destruct (ih_get h l) as [o|]; try discriminate.
  - destruct o; try discriminate; injection P as <- _ _; exact I.
  - destruct o; try discriminate. destruct (nth_error _ i); [|discriminate]. injection P as <- _ _; exact I.
Qed.

Ltac pro_absurd := match goal with H : prologue _ _ = Some (_ :: _, _) |- _ =>
  let HH := fresh in pose proof (prologue_head _ _ _ _ _ H) as HH; cbn in HH; contradiction end.

Section Shapes.
Variables (rd : readings) (glob : nat -> il) (F : flags) (c : ilconfig).

Lemma dk_applyn_shape : forall h n k fn rho stk ea t T, dk rd glob F h (OPapplyn n :: k) fn rho stk ea t T ->
  exists vs stk0, stk = map Sarg vs ++ stk0 /\ length vs = n.
Proof.
  intros h n k fn rho stk ea t T H. remember (OPapplyn n :: k) as code eqn:E.
  destruct H; try discriminate;
    try (destruct (argtail_head pend (OPmakeblock r pars n0 :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPapply n0 :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPappterm n0 :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate).
  destruct (argtail_head pend (OPapplyn n0 :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; [|discriminate].
  injection E as -> ->. destruct pend; [|discriminate]. cbn in *. eauto.
Qed.

Lemma dk_grabrec_shape : forall h r t k fn rho stk ea t0 T, dk rd glob F h (OPgrabrec r t :: k) fn rho stk ea t0 T ->
  exists vs stk0, stk = map Sarg vs ++ stk0 /\ length vs = S ea.
Proof.
  intros h r t k fn rho stk ea t0 T H. remember (OPgrabrec r t :: k) as code eqn:E.
  destruct H; try discriminate;
    try (destruct (argtail_head pend (OPmakeblock r0 pars n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPapplyn n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPapply n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPappterm n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate).
  eauto.
Qed.

Lemma dk_bindfields_absurd : forall h ci pars ctx k fn rho stk ea t T,
  ~ dk rd glob F h (OPbindfields ci pars ctx :: k) fn rho stk ea t T.
Proof.
  intros h ci pars ctx k fn rho stk ea t T H. remember (OPbindfields ci pars ctx :: k) as code eqn:E.
  destruct H; try discriminate;
    try (destruct (argtail_head pend (OPmakeblock r pars0 n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPapplyn n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPapply n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate);
    try (destruct (argtail_head pend (OPappterm n :: k0)) as [E'|(? & ? & E')]; rewrite E' in E; discriminate).
Qed.

Lemma dstate_applyn_shape : forall n k a fn rho stk ea h T,
  dstate rd glob F c (mkistate (OPapplyn n :: k) a fn rho stk ea h) T ->
  exists vs stk0, stk = map Sarg vs ++ stk0 /\ length vs = n.
Proof.
  intros n k a fn rho stk ea h T H. inversion H; subst.
  - eapply dk_applyn_shape; eassumption.
  - pro_absurd.
Qed.

Lemma dstate_grabrec_shape : forall r t k a fn rho stk ea h T,
  dstate rd glob F c (mkistate (OPgrabrec r t :: k) a fn rho stk ea h) T ->
  exists vs stk0, stk = map Sarg vs ++ stk0 /\ length vs = S ea.
Proof.
  intros r t k a fn rho stk ea h T H. inversion H; subst.
  - eapply dk_grabrec_shape; eassumption.
  - eauto.
Qed.

Lemma dstate_bindfields_shape : forall ci pars ctx k a fn rho stk ea h T,
  dstate rd glob F c (mkistate (OPbindfields ci pars ctx :: k) a fn rho stk ea h) T ->
  exists r args, dval h a (mkIApps (Ictor r) args) /\ length args = ci_npar_i ci + iassum ctx.
Proof.
  intros ci pars ctx k a fn rho stk ea h T H. inversion H; subst.
  - exfalso. eapply dk_bindfields_absurd; eassumption.
  - eauto.
  - pro_absurd.
Qed.

Lemma dval_ctor_len : forall h v T, dval h v T -> forall r args, T = mkIApps (Ictor r) args ->
  (forall r' pars prho fs, deref h v = Some (Oblock r' pars prho fs) -> length args = length pars + length fs) /\
  (forall r' as0, deref h v = Some (Oaccu (Actor r') as0) -> length args = length as0).
Proof.
  intros h v T D. destruct D; intros r0 args0 E; cbn [deref]; split; intros; try congruence.
  - rewrite H in H3. injection H3 as <- <- <- <-. apply mkIApps_ctor_inj in E as (_ & <-).
    rewrite length_app, length_map, (dvals_length _ _ _ H2). reflexivity.
  - rewrite H in H2. injection H2 as -> ->. inversion H0; subst.
    apply mkIApps_ctor_inj in E as (_ & <-). exact (eq_sym (dvals_length _ _ _ H1)).
Qed.

(** The number of fields a constructor application gives a branch. *)
Lemma ctor_args_from_length : forall h a r args n fields h1,
  dval h a (mkIApps (Ictor r) args) -> ctor_args_from h n a = Some (fields, h1) ->
  length fields = length args - n.
Proof.
  intros h a r args n fields h1 D E. destruct (dval_ctor_len h a _ D r args eq_refl) as (Lb & La).
  unfold ctor_args_from in E.
  destruct (deref h a) as [o|] eqn:Ed; [|discriminate].
  destruct o as [t rh|f as0 sk|mfix rh|tg ov p rh|r' pars prho fs|na vA vB|at0 as0]; try discriminate.
  - destruct (ih_allocs h (map (fun p => Othunk None None p prho) (skipn n pars))) as [ths h2] eqn:Ea.
    injection E as <- <-. rewrite (Lb _ _ _ _ eq_refl).
    assert (Hl : forall os h h2 ths, ih_allocs h os = (ths, h2) -> length ths = length os).
    { induction os as [|o os IH]; intros h0 h3 ths0 Ea0; cbn [ih_allocs] in Ea0.
      - injection Ea0 as <- _. reflexivity.
      - destruct (ih_alloc h0 o) as [l h4]. destruct (ih_allocs h4 os) as [vs h5] eqn:E4. injection Ea0 as <- _.
        cbn. f_equal. exact (IH _ _ _ E4). }
    rewrite length_app, (Hl _ _ _ _ Ea), length_map, !length_skipn. lia.
  - destruct at0; try discriminate. injection E as <- <-.
    rewrite (La _ _ eq_refl), length_skipn. reflexivity.
Qed.

End Shapes.

Lemma bind_ctx_length : forall ctxo h parv rf sv h', bind_ctx h parv ctxo rf = (sv, h') ->
  nassum_o ctxo <= length rf -> length sv = length ctxo.
Proof.
  induction ctxo as [|[b|] ctxo IH]; intros h parv rf sv h' E L; cbn [bind_ctx] in E.
  - injection E as <- _. reflexivity.
  - destruct (bind_ctx h parv ctxo rf) as [s h1] eqn:E1. destruct (ih_alloc h1 _) as [l h2]. injection E as <- _.
    cbn. f_equal. exact (IH _ _ _ _ _ E1 L).
  - destruct rf as [|a rf]; [cbn in L; lia|].
    destruct (bind_ctx h parv ctxo rf) as [s h1] eqn:E1. injection E as <- _.
    cbn. f_equal. cbn in L. exact (IH _ _ _ _ _ E1 ltac:(lia)).
Qed.

(** ** Globals *)

Lemma cv_glob : forall F c glob h A C stk g v, globals_ok F c glob h -> heap_alloc h -> glob_heap c h ->
  upd_below c h A C stk -> In g C -> inth g (ic_globals c) = Some v -> cv c h A C (upd_locs stk) h v.
Proof.
  intros F c glob h A C stk g v Go Hh Hg B Ig E. rewrite inth_nth_error in E.
  assert (Hlt : g < ng c) by (unfold ng; apply (proj1 (nth_error_Some _ _)); congruence).
  destruct (gl_slot _ _ _ _ Go g Hlt) as (l & Gs). unfold gslot in Gs. rewrite E in Gs. injection Gs as ->.
  assert (Gs : gslot c g l) by exact E.
  destruct (Hg g l Gs) as (o & G & Ao & Lo).
  split; [|split].
  - intros l0 E0. injection E0 as <-. rewrite G. discriminate.
  - intros x Ix R. exfalso.
    assert (Ox : obj_below c h g x).
    { inversion R as [v0 l1 E1|v0 l0 o0 u x0 E1 G1 I R1]; subst.
      - cbn in E1. injection E1 as <-. exists o. auto.
      - cbn in E1. injection E1 as <-. rewrite G in G1. injection G1 as <-.
        rewrite Forall_forall in Lo. pose proof (Lo u I) as Bu.
        destruct (ih_get h x) as [ox|] eqn:Gx.
        + exact (below_obj_below c h g u x ox Bu R1 Gx).
        + exfalso. exact (reach_valloc h u x Hh (heap_alloc_l h l o u Hh G I) R1 Gx). }
    pose proof (upd_below_locs c h A C stk x g B Ix Ox) as FC. rewrite Forall_forall in FC.
    specialize (FC g Ig). lia.
  - intros m FA FC. rewrite Forall_forall in FC. pose proof (FC g Ig) as Hgm.
    apply (below_intro c h m (Vblk l) l o eq_refl G).
    + eapply Forall_impl; [|exact Ao]. intros g0; cbn; lia.
    + eapply Forall_impl; [|exact Lo]. intros u Bu. exact (below_lt c h g m u Bu ltac:(lia)).
    + intros g' Gs'. rewrite (gl_inj _ _ _ _ Go g' g l Gs' Gs). exact Hgm.
Qed.

(** ** Several allocations *)

Lemma cv_allocs : forall c h A C U os h1 vs h2, hgood c h h1 -> (forall x, In x U -> ih_get h x <> None) ->
  (forall o, In o os -> Forall (valloc h1) (ovals o) /\ (forall u, In u (lvals o) -> cv c h A C U h1 u) /\
                         cdom c h A C (obj_atoms o)) ->
  ih_allocs h1 os = (vs, h2) -> hgood c h h2 /\ hsub h1 h2 /\ forall v, In v vs -> cv c h A C U h2 v.
Proof.
  intros c h A C U os; induction os as [|o os IH]; intros h1 vs h2 G HU Ho E; cbn [ih_allocs] in E.
  - injection E as <- <-. split; [exact G|]. split; [apply hsub_refl|]. intros v [].
  - destruct (ih_alloc h1 o) as [l h1'] eqn:E1. destruct (ih_allocs h1' os) as [vs' h2'] eqn:E2.
    injection E as <- <-.
    destruct (Ho o (or_introl eq_refl)) as (Vo & Co & Ao).
    destruct (cv_new c h h1 A C U o l h1' (Vblk l) G HU Vo Co Ao E1 eq_refl) as (G1 & Cl).
    assert (S1 : hsub h1 h1') by exact (ih_alloc_hsub _ _ _ _ (hg_fresh _ _ _ G) E1).
    destruct (IH h1' vs' h2' G1 HU) as (G2 & S2 & Cs); [|exact E2|].
    + intros o' Io'. destruct (Ho o' (or_intror Io')) as (Vo' & Co' & Ao'). split; [|split; [|exact Ao']].
      * eapply Forall_impl; [|exact Vo']. exact (valloc_ext h1 h1' S1).
      * intros u Iu. exact (cv_lift c h h1 h1' A C U u G S1 (Co' u Iu)).
    + split; [exact G2|]. split; [exact (hsub_trans _ _ _ S1 S2)|].
      intros v [<-|Iv]; [exact (cv_lift c h h1' h2' A C U _ G1 S2 Cl)|exact (Cs v Iv)].
Qed.

Lemma cv_bind_ctx : forall c h A C U ctxo h1 parv rf sv h2, hgood c h h1 -> (forall x, In x U -> ih_get h x <> None) ->
  (forall u, In u parv -> cv c h A C U h1 u) -> (forall u, In u rf -> cv c h A C U h1 u) ->
  (forall b, In (Some b) ctxo -> cdom c h A C (atoms_of b)) ->
  bind_ctx h1 parv ctxo rf = (sv, h2) -> hgood c h h2 /\ hsub h1 h2 /\ forall v, In v sv -> cv c h A C U h2 v.
Proof.
  intros c h A C U ctxo; induction ctxo as [|[b|] ctxo IH]; intros h1 parv rf sv h2 G HU Cp Cr Cb E; cbn [bind_ctx] in E.
  - injection E as <- <-. split; [exact G|]. split; [apply hsub_refl|]. intros v [].
  - destruct (bind_ctx h1 parv ctxo rf) as [s h1'] eqn:E1. destruct (ih_alloc h1' _) as [l h2'] eqn:E2.
    injection E as <- <-.
    destruct (IH h1 parv rf s h1' G HU Cp Cr (fun b' Ib' => Cb b' (or_intror Ib')) E1) as (G1 & S1 & Cs).
    assert (Cpar : forall u, In u (s ++ List.rev parv) -> cv c h A C U h1' u).
    { intros u Iu. apply in_app_or in Iu as [Iu|Iu]; [exact (Cs u Iu)|].
      rewrite In_rev' in Iu. exact (cv_lift c h h1 h1' A C U u G S1 (Cp u Iu)). }
    destruct (cv_new c h h1' A C U (Othunk None None b (s ++ List.rev parv)) l h2' (Vblk l) G1 HU) as (G2 & Cl);
      [| | |exact E2|reflexivity|].
    + apply Forall_forall. intros u Iu. exact (proj1 (Cpar u Iu)).
    + intros u Iu. apply Cpar. exact (lenv_sub _ _ _ Iu).
    + exact (Cb b (or_introl eq_refl)).
    + assert (S2 : hsub h1' h2') by exact (ih_alloc_hsub _ _ _ _ (hg_fresh _ _ _ G1) E2).
      split; [exact G2|]. split; [exact (hsub_trans _ _ _ S1 S2)|].
      intros v [<-|Iv]; [exact Cl|exact (cv_lift c h h1' h2' A C U v G1 S2 (Cs v Iv))].
  - destruct rf as [|a rf].
    + injection E as <- <-. split; [exact G|]. split; [apply hsub_refl|]. intros v [].
    + destruct (bind_ctx h1 parv ctxo rf) as [s h1'] eqn:E1. injection E as <- <-.
      destruct (IH h1 parv rf s h1' G HU Cp (fun u Iu => Cr u (or_intror Iu)) (fun b' Ib' => Cb b' (or_intror Ib')) E1)
        as (G1 & S1 & Cs).
      split; [exact G1|]. split; [exact S1|].
      intros v [<-|Iv]; [exact (cv_lift c h h1 h1' A C U a G S1 (Cr a (or_introl eq_refl)))|exact (Cs v Iv)].
Qed.

(** * Proofs of [ILAcyc] — part 6: helpers for the rows *)

Section Rows.
Variable c : ilconfig.

Lemma cv_root : forall s h' v, ainv c s -> hgood c (is_heap s) h' -> In v (roots s) ->
  forall C U, cv c (is_heap s) (roots s) C U h' v.
Proof.
  intros s h' v AI G Iv C U. apply cv_self; [exact G|exact (ai_heap _ _ AI)|exact Iv|].
  pose proof (ai_roots_valloc c s AI) as V. rewrite Forall_forall in V. exact (V v Iv).
Qed.

Lemma ai_same_stack : forall s h' code' a' fn' rho' ea', ainv c s -> hgood c (is_heap s) h' ->
  Forall (valloc h') (a' :: fn' :: rho') ->
  (forall v, In v (roots (mkistate code' a' fn' rho' (is_stack s) ea' h')) ->
     cv c (is_heap s) (roots s) (code_atoms (is_code s)) (upd_locs (is_stack s)) h' v) ->
  cdom c (is_heap s) (roots s) (code_atoms (is_code s)) (code_atoms code') ->
  (forall k, code' <> OPupdate :: k) ->
  ainv c (mkistate code' a' fn' rho' (is_stack s) ea' h').
Proof.
  intros s h' code' a' fn' rho' ea' AI G V Cv Cd N.
  pose proof (ai_parts c s AI) as (_ & _ & _ & Vs).
  change (mkistate code' a' fn' rho' (is_stack s) ea' h') with (mkistate code' a' fn' rho' (map Sarg [] ++ is_stack s) ea' h').
  apply (ai_top c (is_heap s) (roots s) (code_atoms (is_code s)) (is_stack s) h' code' a' fn' rho' [] ea'
           (ai_heap _ _ AI) G Vs (ai_uok _ _ AI) (ai_below _ _ AI)).
  - rewrite app_nil_r. exact V.
  - exact Cv.
  - exact Cd.
  - intros k l E. exfalso. exact (N k E).
Qed.

Lemma cdom_incl : forall h A C C', incl C' C -> cdom c h A C C'.
Proof. intros h A C C' I m _ FC. exact (Forall_incl _ _ _ _ I FC). Qed.

(** The atoms of an object reached from a covered value are bounded. *)
Lemma cdom_obj : forall h A C U h' v l o, hgood c h h' -> cv c h A C U h' v -> vloc v = Some l ->
  ih_get h' l = Some o -> forall C', incl C' (obj_atoms o) -> cdom c h A C C'.
Proof.
  intros h A C U h' v l o G (_ & _ & Bv) El Gl C' I m FA FC.
  destruct (below_obj c h' m v l o (Bv m FA FC) (reach_here h' v l El) Gl) as (Ao & _).
  exact (Forall_incl _ _ _ _ I Ao).
Qed.

Lemma cdom_deref : forall h A C U h' v o, hgood c h h' -> cv c h A C U h' v -> deref h' v = Some o ->
  forall C', incl C' (obj_atoms o) -> cdom c h A C C'.
Proof.
  intros h A C U h' v o G Cv E. destruct (deref_vloc h' v o E) as (l & El & Gl).
  exact (cdom_obj h A C U h' v l o G Cv El Gl).
Qed.

(** Returning a fresh accumulator to the frame below [S ea] arguments. *)
Lemma ai_accu_return : forall s hh vs code f e n tl o l h',
  ainv c s -> hgood c (is_heap s) hh ->
  stack_ok c (is_heap s) (is_stack s) ->
  is_stack s = map Sarg vs ++ Sframe code f e n :: tl ->
  ih_alloc hh o = (l, h') -> Forall (valloc hh) (ovals o) ->
  (forall u, In u (lvals o) -> cv c (is_heap s) (rev vs ++ roots s) (code_atoms (is_code s)) (upd_locs (Sframe code f e n :: tl)) hh u) ->
  cdom c (is_heap s) (rev vs ++ roots s) (code_atoms (is_code s)) (obj_atoms o) ->
  ainv c (mkistate code (Vblk l) f e tl n h').
Proof.
  intros s hh vs code f e n tl o l h' AI G Hst Es Ea Vo Co Ao.
  assert (HU : forall x, In x (upd_locs (Sframe code f e n :: tl)) -> ih_get (is_heap s) x <> None).
  { intros x Ix. pose proof (ai_uok _ _ AI) as U. rewrite Es in U. apply uok_args in U.
    destruct (uok_thunks _ _ _ x U Ix) as (tg & p & rho & Gx). congruence. }
  destruct (cv_new c (is_heap s) hh _ _ _ o l h' (Vblk l) G HU Vo Co Ao Ea eq_refl) as (G' & Cl).
  apply (ai_pop c s vs code f e n tl h' (Vblk l) AI Es G'); [|exact Cl].
  rewrite Es in Hst. exact (frame_upd c _ vs code f e n tl Hst).
Qed.

Lemma In_rev_app_l : forall (v : ilvalue) vs A, In v vs -> In v (rev vs ++ A).
Proof. intros v vs A I. apply in_or_app. left. rewrite In_rev'. exact I. Qed.

Lemma In_rev_app_r : forall (v : ilvalue) vs A, In v A -> In v (rev vs ++ A).
Proof. intros v vs A I. apply in_or_app. right. exact I. Qed.

End Rows.

(** [GRABREC]'s body, named. *)
Definition grabrec_body (F : flags) (r : nat) (t : il) (k : icont) (s' : istate) : option ioutcome :=
  let h := is_heap s' in
  let stk := is_stack s' in
  let ea := is_ea s' in
  let unfold_it :=
    f_fix F && Nat.leb r ea &&
    match stack_val stk r with Some v => is_ctor h v | None => false end in
  if unfold_it then
    if f_beta F || Nat.eqb (nest_arity t) 0 then
      Some (IRunning (mkistate k (is_accu s') (is_fn s') (is_env s') stk ea h))
    else
      let (lc, h1) := ih_alloc h (Oclos t (is_env s')) in
      match stack_args stk (S ea), idrop (S ea) stk with
      | Some vs, Some rest =>
          let (l, h2) := ih_alloc h1 (Oaccu (Aclos (Vblk lc)) vs) in
          match rest with
          | Sframe code f e n :: tl => Some (IRunning (mkistate code (Vblk l) f e tl n h2))
          | _ => None
          end
      | _, _ => None
      end
  else if Nat.ltb ea r then
    match stack_args stk (S ea), idrop (S ea) stk with
    | Some vs, Some rest =>
        let (l, h') := ih_alloc h (Opap (is_fn s') vs false) in
        match rest with
        | Sframe code f e n :: tl => Some (IRunning (mkistate code (Vblk l) f e tl n h'))
        | _ => None
        end
    | _, _ => None
    end
  else
    match stack_args stk r, idrop r stk with
    | Some firstargs, Some stk1 =>
        let (lf, h1) := ih_alloc h (Opap (is_fn s') firstargs true) in
        match stk1 with
        | Sarg recarg :: stk2 =>
            let e := ea - r in
            match stack_args stk2 e, idrop e stk2 with
            | Some extra, Some stk3 =>
                let (lb, h2) := ih_alloc h1 (Oaccu (Afix recarg (Vblk lf)) extra) in
                match stk3 with
                | Sframe code f en n :: tl => Some (IRunning (mkistate code (Vblk lb) f en tl n h2))
                | _ => None
                end
            | _, _ => None
            end
        | _ => None
        end
    | _, _ => None
    end.

Lemma istep_grabrec : forall F c r t k a fn rho stk ea h,
  istep_opt F c (mkistate (OPgrabrec r t :: k) a fn rho stk ea h) =
  if f_fix F && Nat.leb r ea then
    match stack_val stk r with
    | Some v0 =>
        if il_is_thunk h v0 then
          match il_read_through (il_rt_fuel h) h v0 with
          | Some w =>
              match ireplace r (Sarg w) stk with
              | Some stk' =>
                  let s' := mkistate (OPgrabrec r t :: k) a fn rho stk' ea h in
                  if il_is_thunk h w then il_force s' w (OPgrabrec r t :: k) else grabrec_body F r t k s'
              | None => None
              end
          | None => None
          end
        else grabrec_body F r t k (mkistate (OPgrabrec r t :: k) a fn rho stk ea h)
    | None => None
    end
  else grabrec_body F r t k (mkistate (OPgrabrec r t :: k) a fn rho stk ea h).
Proof. reflexivity. Qed.

Lemma In_map_Sarg_split : forall vs1 x vs2 (tl : list islot),
  map Sarg vs1 ++ Sarg x :: map Sarg vs2 ++ tl = map Sarg (vs1 ++ x :: vs2) ++ tl.
Proof. intros. rewrite map_app, <- app_assoc. reflexivity. Qed.

Lemma grabrec_body_ainv : forall F c r t k a fn rho stk ea h s',
  ainv c (mkistate (OPgrabrec r t :: k) a fn rho stk ea h) -> hfresh h -> stack_ok c h stk ->
  code_ok c h (OPgrabrec r t :: k) fn rho ->
  grabrec_body F r t k (mkistate (OPgrabrec r t :: k) a fn rho stk ea h) = Some (IRunning s') -> ainv c s'.
Proof.
  intros F c r t k a fn rho stk ea h s' AI Hf Hst Hc E.
  unfold grabrec_body in E. cbn [is_heap is_stack is_ea is_accu is_fn is_env] in E.
  pose proof AI as [Hh V Ha Ho Hg U B Hu]. cbn [is_heap is_stack is_code is_fn is_accu is_env] in *.
  pose proof (ai_parts c _ AI) as (Va & Vf & Vr & Vs). cbn [is_heap is_stack is_accu is_fn is_env] in Va, Vf, Vr, Vs.
  set (s := mkistate (OPgrabrec r t :: k) a fn rho stk ea h) in *.
  assert (G : hgood c h h) by (apply hgood_refl; assumption).
  cbn [code_ok] in Hc. destruct Hc as (_ & _ & Ek & _).
  assert (Ra : In a (roots s)) by (apply (roots_accu s); reflexivity).
  assert (Rf : In fn (roots s)) by (apply (roots_fn s)).
  assert (Rt : forall v, In v (lenv (fvs 0 t) rho) -> In v (roots s)).
  { intros v Iv. apply (roots_env s). cbn [is_code is_env kfv opf]. apply (lenv_mono (fvs 0 t)); [|exact Iv].
    intros i Ii. apply in_or_app. left. exact Ii. }
  destruct (f_fix F && Nat.leb r ea && match stack_val stk r with Some v => is_ctor h v | None => false end).
  - destruct (f_beta F || Nat.eqb (nest_arity t) 0).
    + injection E as <-. apply (ai_same_stack c s h k a fn rho ea AI G).
      * constructor; [exact Va|]. constructor; [exact Vf|exact Vr].
      * intros v Iv. apply (cv_root c s h v AI G). apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
        destruct Iv as [(_ & ->)|[->|Iv]]; [exact Ra|exact Rf|].
        apply (roots_env s). exact (lenv_mono _ _ _ (kfv_tail (OPgrabrec r t) k I) _ Iv).
      * apply cdom_incl. apply atoms_tail.
      * intros k' E'. rewrite Ek in E'. discriminate.
    + destruct (ih_alloc h (Oclos t rho)) as [lc h1] eqn:E1.
      destruct (stack_args stk (S ea)) as [vs|] eqn:Ev; [|discriminate].
      destruct (idrop (S ea) stk) as [rest|] eqn:Er; [|discriminate].
      destruct (ih_alloc h1 (Oaccu (Aclos (Vblk lc)) vs)) as [l h2] eqn:E2.
      destruct rest as [|[x|code f e n] tl]; try discriminate. injection E as <-.
      destruct (stack_args_split _ _ _ _ Ev Er) as (Es & _).
      assert (HU : forall x, In x (upd_locs (Sframe code f e n :: tl)) -> ih_get h x <> None).
      { intros x Ix. rewrite Es in U. apply uok_args in U.
        destruct (uok_thunks _ _ _ x U Ix) as (tg & p & rho0 & Gx). congruence. }
      set (A := rev vs ++ roots s).
      destruct (cv_new c h h A (code_atoms (OPgrabrec r t :: k)) _ (Oclos t rho) lc h1 (Vblk lc) G HU Vr) as (G1 & Clc);
        [| |exact E1|reflexivity|].
      * intros u Iu. apply cv_self; [exact G|exact Hh|apply In_rev_app_r; exact (Rt u Iu)|].
        rewrite Forall_forall in Vr. exact (Vr u (lenv_sub _ _ _ Iu)).
      * apply cdom_incl. intros g Ig. apply in_or_app. left. exact Ig.
      * assert (Vvs : Forall (valloc h) vs).
        { rewrite Es, stack_vals_args in Vs. apply Forall_app in Vs. exact (proj1 Vs). }
        apply (ai_accu_return c s h1 vs code f e n tl _ l h2 AI G1 Hst Es E2).
        -- cbn [ovals atom_ovals app]. constructor; [exact (proj1 Clc)|].
           eapply Forall_impl; [|exact Vvs]. exact (valloc_ext h h1 (hg_sub _ _ _ G1)).
        -- intros u Iu. cbn [lvals latom atom_ovals app] in Iu. destruct Iu as [<-|Iu]; [exact Clc|].
           apply cv_self; [exact G1|exact Hh|apply In_rev_app_l; exact Iu|].
           rewrite Forall_forall in Vvs. exact (Vvs u Iu).
        -- intros m _ _. constructor.
  - assert (Pop : forall vs code f e n tl o l h2, stk = map Sarg vs ++ Sframe code f e n :: tl ->
              ih_alloc h o = (l, h2) -> Forall (valloc h) (ovals o) ->
              (forall u, In u (lvals o) -> u = fn \/ In u vs) -> obj_atoms o = [] ->
              ainv c (mkistate code (Vblk l) f e tl n h2)).
    { intros vs code f e n tl o l h2 Es Ea Vo Io Ao.
      apply (ai_accu_return c s h vs code f e n tl o l h2 AI G Hst Es Ea Vo).
      - intros u Iu. apply cv_self; [exact G|exact Hh| |].
        + destruct (Io u Iu) as [->|Iu']; [apply In_rev_app_r; exact Rf|apply In_rev_app_l; exact Iu'].
        + rewrite Forall_forall in Vo. exact (Vo u (lvals_sub _ _ Iu)).
      - rewrite Ao. intros m _ _. constructor. }
    destruct (Nat.ltb ea r).
    + destruct (stack_args stk (S ea)) as [vs|] eqn:Ev; [|discriminate].
      destruct (idrop (S ea) stk) as [rest|] eqn:Er; [|discriminate].
      destruct (ih_alloc h (Opap fn vs false)) as [l h2] eqn:E2.
      destruct rest as [|[x|code f e n] tl]; try discriminate. injection E as <-.
      destruct (stack_args_split _ _ _ _ Ev Er) as (Es & _).
      assert (Vvs : Forall (valloc h) vs).
      { rewrite Es, stack_vals_args in Vs. apply Forall_app in Vs. exact (proj1 Vs). }
      apply (Pop vs code f e n tl _ l h2 Es E2); [constructor; assumption| |reflexivity].
      intros u [<-|Iu]; [left; reflexivity|right; exact Iu].
    + destruct (stack_args stk r) as [fa|] eqn:Ev1; [|discriminate].
      destruct (idrop r stk) as [stk1|] eqn:Er1; [|discriminate].
      destruct (ih_alloc h (Opap fn fa true)) as [lf h1] eqn:E1.
      destruct stk1 as [|[recarg|? ? ? ?] stk2]; try discriminate.
      destruct (stack_args stk2 (ea - r)) as [extra|] eqn:Ev2; [|discriminate].
      destruct (idrop (ea - r) stk2) as [stk3|] eqn:Er2; [|discriminate].
      destruct (ih_alloc h1 (Oaccu (Afix recarg (Vblk lf)) extra)) as [lb h2] eqn:E2.
      destruct stk3 as [|[x|code f en n] tl]; try discriminate. injection E as <-.
      destruct (stack_args_split _ _ _ _ Ev1 Er1) as (Es1 & _).
      destruct (stack_args_split _ _ _ _ Ev2 Er2) as (Es2 & _).
      rewrite Es2, In_map_Sarg_split in Es1. set (vs := fa ++ recarg :: extra) in *.
      assert (Vvs : Forall (valloc h) vs).
      { rewrite Es1, stack_vals_args in Vs. apply Forall_app in Vs. exact (proj1 Vs). }
      assert (Ivs : forall u, In u fa \/ u = recarg \/ In u extra -> In u vs).
      { intros u [Iu|[<-|Iu]]; unfold vs; apply in_or_app; [left; exact Iu|right; left; reflexivity|right; right; exact Iu]. }
      assert (HU : forall x, In x (upd_locs (Sframe code f en n :: tl)) -> ih_get h x <> None).
      { intros x Ix. rewrite Es1 in U. apply uok_args in U.
        destruct (uok_thunks _ _ _ x U Ix) as (tg & p & rho0 & Gx). congruence. }
      set (A := rev vs ++ roots s).
      assert (Cvs : forall u, In u vs -> cv c h A (code_atoms (OPgrabrec r t :: k)) (upd_locs (Sframe code f en n :: tl)) h u).
      { intros u Iu. apply cv_self; [exact G|exact Hh|apply In_rev_app_l; exact Iu|].
        rewrite Forall_forall in Vvs. exact (Vvs u Iu). }
      destruct (cv_new c h h A (code_atoms (OPgrabrec r t :: k)) _ (Opap fn fa true) lf h1 (Vblk lf) G HU)
        as (G1 & Clf); [| |intros m _ _; constructor|exact E1|reflexivity|].
      * constructor; [exact Vf|]. rewrite Forall_forall in Vvs |- *. intros u Iu. apply Vvs, Ivs. left; exact Iu.
      * intros u Iu. cbn [lvals ovals] in Iu. destruct Iu as [<-|Iu].
        -- apply cv_self; [exact G|exact Hh|apply In_rev_app_r; exact Rf|exact Vf].
        -- apply Cvs, Ivs. left; exact Iu.
      * apply (ai_accu_return c s h1 vs code f en n tl _ lb h2 AI G1 Hst Es1 E2).
        -- cbn [ovals atom_ovals]. constructor; [|constructor; [exact (proj1 Clf)|]].
           ++ apply (valloc_ext h h1 (hg_sub _ _ _ G1)). rewrite Forall_forall in Vvs. apply Vvs, Ivs. right; left; reflexivity.
           ++ rewrite Forall_forall in Vvs |- *. intros u Iu. apply (valloc_ext h h1 (hg_sub _ _ _ G1)). apply Vvs, Ivs. right; right; exact Iu.
        -- intros u Iu. cbn [lvals latom atom_ovals app] in Iu. destruct Iu as [<-|[<-|Iu]].
           ++ apply (cv_lift c h h h1 _ _ _ _ G (hg_sub _ _ _ G1)). apply Cvs, Ivs. right; left; reflexivity.
           ++ exact Clf.
           ++ apply (cv_lift c h h h1 _ _ _ _ G (hg_sub _ _ _ G1)). apply Cvs, Ivs. right; right; exact Iu.
        -- intros m _ _. constructor.
Qed.

(** ** Constructor arguments *)

Lemma In_lenv_flat : forall (pars : list il) p prho u, In p pars -> In u (lenv (fvs 0 p) prho) ->
  In u (lenv (flat_map (fvs 0) pars) prho).
Proof.
  intros pars p prho u Ip Iu. apply (lenv_mono (fvs 0 p)); [|exact Iu].
  intros i Ii. apply in_flat_map. eauto.
Qed.

Lemma cv_ctor_args_from : forall c h A C U hh a n fields h1, hgood c h hh ->
  (forall x, In x U -> ih_get h x <> None) -> cv c h A C U hh a ->
  ctor_args_from hh n a = Some (fields, h1) ->
  hgood c h h1 /\ hsub hh h1 /\ forall v, In v fields -> cv c h A C U h1 v.
Proof.
  intros c h A C U hh a n fields h1 G HU Ca E. unfold ctor_args_from in E.
  destruct (deref hh a) as [o|] eqn:Ed; [|discriminate].
  pose proof (valloc_deref hh a o (hg_alloc _ _ _ G) Ed) as Vo.
  destruct o as [t rh|f as0 sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|at0 as0]; try discriminate.
  - destruct (ih_allocs hh (map (fun p => Othunk None None p prho) (skipn n pars))) as [ths h2] eqn:Ea.
    injection E as <- <-. cbn [ovals] in Vo. apply Forall_app in Vo as (Vp & Vfs).
    destruct (cv_allocs c h A C U (map (fun p => Othunk None None p prho) (skipn n pars)) hh ths h2 G HU) as (G2 & S2 & Cs); [|exact Ea|].
    + intros o Io. apply in_map_iff in Io as (p & <- & Ip). apply In_skipn' in Ip.
      split; [exact Vp|]. split.
      * intros u Iu. apply (cv_deref c h hh A C U a (Oblock r pars prho fs) u G Ed); [|exact Ca].
        cbn [lvals]. apply in_or_app. left. exact (In_lenv_flat pars p prho u Ip Iu).
      * apply (cdom_deref c h A C U hh a _ G Ca Ed). intros g Ig. cbn [obj_atoms]. apply in_flat_map. eauto.
    + split; [exact G2|]. split; [exact S2|].
      intros v Iv. apply in_app_or in Iv as [Iv|Iv]; [exact (Cs v Iv)|].
      apply (cv_lift c h hh h2 A C U v G S2). apply (cv_deref c h hh A C U a (Oblock r pars prho fs) v G Ed); [|exact Ca].
      cbn [lvals]. apply in_or_app. right. exact (In_skipn' _ _ _ _ Iv).
  - destruct at0; try discriminate. injection E as <- <-.
    split; [exact G|]. split; [apply hsub_refl|]. intros v Iv.
    apply (cv_deref c h hh A C U a _ v G Ed); [|exact Ca]. cbn [lvals latom atom_ovals app]. exact (In_skipn' _ _ _ _ Iv).
Qed.

Lemma cv_ctor_arg : forall c h A C U hh a i v h1, hgood c h hh ->
  (forall x, In x U -> ih_get h x <> None) -> cv c h A C U hh a ->
  ctor_arg hh i a = Some (v, h1) -> hgood c h h1 /\ hsub hh h1 /\ cv c h A C U h1 v.
Proof.
  intros c h A C U hh a i v h1 G HU Ca E. unfold ctor_arg in E.
  destruct (deref hh a) as [o|] eqn:Ed; [|discriminate].
  pose proof (valloc_deref hh a o (hg_alloc _ _ _ G) Ed) as Vo.
  destruct o as [t rh|f as0 sk|mfix rh|tg ov p rh|r pars prho fs|na vA vB|at0 as0]; try discriminate.
  - cbn [ovals] in Vo. apply Forall_app in Vo as (Vp & Vfs).
    destruct (nth_error pars i) as [p|] eqn:Ep.
    + destruct (ih_alloc hh (Othunk None None p prho)) as [l h2] eqn:Ea. injection E as <- <-.
      destruct (cv_new c h hh A C U (Othunk None None p prho) l h2 (Vblk l) G HU Vp) as (G2 & Cl);
        [| |exact Ea|reflexivity|].
      * intros u Iu. apply (cv_deref c h hh A C U a (Oblock r pars prho fs) u G Ed); [|exact Ca].
        cbn [lvals]. apply in_or_app. left. exact (In_lenv_flat pars p prho u (nth_error_In _ _ Ep) Iu).
      * apply (cdom_deref c h A C U hh a _ G Ca Ed). intros g Ig. cbn [obj_atoms]. apply in_flat_map.
        exists p. split; [exact (nth_error_In _ _ Ep)|exact Ig].
      * split; [exact G2|]. split; [exact (ih_alloc_hsub _ _ _ _ (hg_fresh _ _ _ G) Ea)|exact Cl].
    + destruct (nth_error fs (i - length pars)) as [w|] eqn:Ew; [|discriminate]. injection E as <- <-.
      split; [exact G|]. split; [apply hsub_refl|].
      apply (cv_deref c h hh A C U a (Oblock r pars prho fs) w G Ed); [|exact Ca].
      cbn [lvals]. apply in_or_app. right. exact (nth_error_In _ _ Ew).
  - destruct at0; try discriminate. destruct (nth_error as0 i) as [w|] eqn:Ew; [|discriminate].
    injection E as <- <-. split; [exact G|]. split; [apply hsub_refl|].
    apply (cv_deref c h hh A C U a _ w G Ed); [|exact Ca]. cbn [lvals latom atom_ovals app]. exact (nth_error_In _ _ Ew).
Qed.

(** ** The common rows: a new accumulator, same registers and stack *)

Lemma ai_next : forall c s v k', ainv c s -> hfresh (is_heap s) ->
  cv c (is_heap s) (roots s) (code_atoms (is_code s)) (upd_locs (is_stack s)) (is_heap s) v ->
  incl (kfv k') (kfv (is_code s)) -> incl (code_atoms k') (code_atoms (is_code s)) ->
  (forall kk, k' <> OPupdate :: kk) ->
  ainv c (mkistate k' v (is_fn s) (is_env s) (is_stack s) (is_ea s) (is_heap s)).
Proof.
  intros c s v k' AI Hf Cv Kk Ak Nk. pose proof AI as [Hh _ Ha Ho Hg _ _ _].
  assert (G : hgood c (is_heap s) (is_heap s)) by (apply hgood_refl; assumption).
  pose proof (ai_parts c s AI) as (_ & Vf & Vr & _).
  apply (ai_same_stack c s (is_heap s) k' v (is_fn s) (is_env s) (is_ea s) AI G).
  - constructor; [exact (proj1 Cv)|]. constructor; [exact Vf|exact Vr].
  - intros u Iu. apply roots_inv in Iu. cbn [is_code is_accu is_fn is_env] in Iu.
    destruct Iu as [(_ & ->)|[->|Iu]]; [exact Cv|apply cv_root; [exact AI|exact G|apply roots_fn]|].
    apply cv_root; [exact AI|exact G|]. apply roots_env. exact (lenv_mono _ _ _ Kk _ Iu).
  - apply cdom_incl. exact Ak.
  - exact Nk.
Qed.

Lemma ai_alloc_next : forall c s o l h' v k', ainv c s -> hfresh (is_heap s) ->
  ih_alloc (is_heap s) o = (l, h') -> vloc v = Some l ->
  Forall (valloc (is_heap s)) (ovals o) -> (forall u, In u (lvals o) -> In u (roots s)) ->
  incl (obj_atoms o) (code_atoms (is_code s)) ->
  incl (kfv k') (kfv (is_code s)) -> incl (code_atoms k') (code_atoms (is_code s)) ->
  (forall kk, k' <> OPupdate :: kk) ->
  ainv c (mkistate k' v (is_fn s) (is_env s) (is_stack s) (is_ea s) h').
Proof.
  intros c s o l h' v k' AI Hf Ea El Vo Io Ao Kk Ak Nk. pose proof AI as [Hh _ Ha Ho Hg U _ _].
  assert (G : hgood c (is_heap s) (is_heap s)) by (apply hgood_refl; assumption).
  pose proof (ai_parts c s AI) as (_ & Vf & Vr & _).
  assert (HU : forall x, In x (upd_locs (is_stack s)) -> ih_get (is_heap s) x <> None).
  { intros x Ix. destruct (uok_thunks _ _ _ x U Ix) as (tg & p & rho & Gx). congruence. }
  destruct (cv_new c (is_heap s) (is_heap s) (roots s) (code_atoms (is_code s)) (upd_locs (is_stack s)) o l h' v G HU Vo)
    as (G1 & Cv); [intros u Iu; apply cv_root; [exact AI|exact G|exact (Io u Iu)]|apply cdom_incl; exact Ao|exact Ea|exact El|].
  assert (S1 : hsub (is_heap s) h') by exact (hg_sub _ _ _ G1).
  apply (ai_same_stack c s h' k' v (is_fn s) (is_env s) (is_ea s) AI G1).
  - constructor; [exact (proj1 Cv)|]. constructor; [exact (valloc_ext _ _ S1 _ Vf)|].
    eapply Forall_impl; [|exact Vr]. exact (valloc_ext _ _ S1).
  - intros u Iu. apply roots_inv in Iu. cbn [is_code is_accu is_fn is_env] in Iu.
    destruct Iu as [(_ & ->)|[->|Iu]]; [exact Cv|apply cv_root; [exact AI|exact G1|apply roots_fn]|].
    apply cv_root; [exact AI|exact G1|]. apply roots_env. exact (lenv_mono _ _ _ Kk _ Iu).
  - apply cdom_incl. exact Ak.
  - exact Nk.
Qed.

Lemma In_lreplace_self : forall (A : Type) r (x : A) l, r < length l -> In x (lreplace r x l).
Proof.
  intros A r; induction r as [|r IH]; intros x [|y l] H; cbn in H |- *; try lia.
  - left; reflexivity.
  - right. apply IH. lia.
Qed.

Lemma cv_A : forall c s vs stk0 h' v, ainv c s -> is_stack s = map Sarg vs ++ stk0 -> hgood c (is_heap s) h' ->
  In v (rev vs ++ roots s) -> forall C U, cv c (is_heap s) (rev vs ++ roots s) C U h' v.
Proof.
  intros c s vs stk0 h' v AI Es G Iv C U. apply cv_self; [exact G|exact (ai_heap _ _ AI)|exact Iv|].
  apply in_app_or in Iv as [Iv|Iv].
  - pose proof (ai_parts c s AI) as (_ & _ & _ & Vs). rewrite Es, stack_vals_args in Vs.
    apply Forall_app in Vs as (Vs & _). rewrite Forall_forall in Vs. apply Vs. rewrite In_rev' in Iv. exact Iv.
  - pose proof (ai_roots_valloc c s AI) as VR. rewrite Forall_forall in VR. exact (VR v Iv).
Qed.

Lemma obj_atoms_accu : forall a0 x y, obj_atoms (Oaccu a0 x) = obj_atoms (Oaccu a0 y).
Proof. intros [] x y; reflexivity. Qed.

(** * Proofs of [ILAcyc] — part 7: the step *)

Ltac step_unfold Hs := unfold istep_opt in Hs;
  cbv beta zeta iota delta [is_stack is_ea is_heap is_accu is_env is_fn is_code] in Hs.

Ltac nonupd_core := subst;
  match goal with Hc : code_ok _ _ _ _ _ |- _ =>
    cbn [code_ok] in Hc; inversion Hc; subst;
    try match goal with H : wfc _ _ (OPupdate :: _) |- _ => inversion H end
  end.
Ltac nonupd := let kk := fresh "kk" in let E := fresh "E" in intros kk E; nonupd_core.
Ltac nonupd2 := let kk := fresh "kk" in let l := fresh "l" in let E := fresh "E" in
  intros kk l E; exfalso; nonupd_core.

Theorem acyc_step_dev : forall F c glob s s', inv F c glob s -> ainv c s ->
  istep_opt F c s = Some (IRunning s') -> ainv c s'.
Proof.
  intros F c glob [code a fn rho stk ea h] s' Iv AI Hs.
  destruct Iv as [(T & Hd) Hw Hgo Hhw Hc Hst]. cbn [is_code is_accu is_fn is_env is_stack is_ea is_heap] in *.
  assert (Hf : hfresh h) by exact (wfh_fresh _ _ _ _ Hw).
  pose proof AI as [Hh V Ha Ho Hg U B Hu]. cbn [is_code is_accu is_fn is_env is_stack is_ea is_heap] in *.
  destruct (ai_parts c _ AI) as (Va & Vf & Vr & Vs). cbn [is_accu is_fn is_env is_stack is_heap] in Va, Vf, Vr, Vs.
  assert (G : hgood c h h) by (apply hgood_refl; assumption).
  assert (HU : forall x, In x (upd_locs stk) -> ih_get h x <> None).
  { intros x Ix. destruct (uok_thunks _ _ _ x U Ix) as (tg & p & rho0 & Gx). congruence. }
  destruct code as [|op k]; [discriminate|].
  assert (Rf : In fn (roots (mkistate (op :: k) a fn rho stk ea h))) by exact (roots_fn (mkistate (op :: k) a fn rho stk ea h)).
  assert (Rk : forall v, In v (lenv (kfv (op :: k)) rho) -> In v (roots (mkistate (op :: k) a fn rho stk ea h)))
    by (intros v Iv; exact (roots_env (mkistate (op :: k) a fn rho stk ea h) v Iv)).
  assert (Ra : reads_accu (op :: k) = true -> In a (roots (mkistate (op :: k) a fn rho stk ea h)))
    by (intros E; exact (roots_accu (mkistate (op :: k) a fn rho stk ea h) E)).
  assert (CR : forall v, In v (roots (mkistate (op :: k) a fn rho stk ea h)) ->
             cv c h (roots (mkistate (op :: k) a fn rho stk ea h)) (code_atoms (op :: k)) (upd_locs stk) h v)
    by (intros v Iv; apply cv_root; [exact AI|exact G|exact Iv]).
  assert (Kt : forall o, nobind o -> incl (kfv k) (kfv (o :: k))) by (intros o N; exact (kfv_tail o k N)).
  destruct op as [u|i|g| |na A|j|resume|n|n|n| | |t skip|r t| |t|mfix i|r|r pars sz|na|ci pars ctx|p
                 |ci pars pr brs bk|ci pars pr brs| |p| | | ].
  - (* OPeval *)
    assert (Exp : forall mr, ainv c (mkistate (expand mr u k) a fn rho stk ea h)).
    { intros mr. destruct (expand_head mr u k) as (Er & En). destruct (kfv_expand mr u k) as (Kf & Kfa).
      apply (ai_same_stack c (mkistate (OPeval u :: k) a fn rho stk ea h) h _ a fn rho ea AI G).
      - constructor; [exact Va|constructor; [exact Vf|exact Vr]].
      - intros v Iv. apply CR. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
        destruct Iv as [(Er' & _)|[->|Iv]]; [rewrite Er in Er'; discriminate|exact Rf|].
        apply Rk. exact (lenv_mono _ _ _ Kf _ Iv).
      - apply cdom_incl. exact Kfa.
      - exact En. }
    step_unfold Hs. destruct u; cbv beta iota in Hs; try (injection Hs as <-; exact (Exp (ILMachine.mr c))).
    destruct (f_zeta F); cbv beta iota in Hs; [injection Hs as <-; exact (Exp (ILMachine.mr c))|].
    destruct (ih_alloc h _) as [l h1] eqn:Ea. injection Hs as <-.
    apply (ai_alloc_next c _ _ l h1 (Vblk l) k AI Hf Ea eq_refl).
    + cbn [ovals atom_ovals]. rewrite app_nil_r. exact Vr.
    + intros v Iv. cbn [lvals latom] in Iv. rewrite app_nil_r in Iv. apply Rk. cbn [kfv opf].
      apply (lenv_mono (fvs 0 (Ilet a0 u1 u2 u3))); [apply incl_appl, incl_refl|exact Iv].
    + cbn [is_code]. rewrite code_atoms_cons. apply incl_appl, incl_refl.
    + apply Kt. exact I.
    + apply atoms_tail.
    + nonupd.
  - (* OPaccess *)
    step_unfold Hs. destruct (inth i rho) as [v|] eqn:Ei; [|discriminate]. injection Hs as <-.
    apply (ai_next c (mkistate (OPaccess i :: k) a fn rho stk ea h) v k AI Hf).
    + apply CR. apply Rk. apply In_lenv. exists i. split; [left; reflexivity|]. rewrite <- inth_nth_error. exact Ei.
    + intros x Ix. right. exact Ix.
    + apply atoms_tail.
    + nonupd.
  - (* OPgetglobal *)
    step_unfold Hs. destruct (inth g (ic_globals c)) as [v|] eqn:Ei; [|discriminate]. injection Hs as <-.
    apply (ai_next c (mkistate (OPgetglobal g :: k) a fn rho stk ea h) v k AI Hf).
    + apply (cv_glob F c glob h _ _ stk g v Hgo Hh Hg B); [left; reflexivity|exact Ei].
    + intros x Ix. exact Ix.
    + apply atoms_tail.
    + nonupd.
  - (* OPpusharg *)
    step_unfold Hs. injection Hs as <-.
    change (Sarg a :: stk) with (map Sarg [a] ++ stk).
    apply (ai_top c h _ _ stk h k a fn rho [a] ea Hh G Vs U B).
    + constructor; [exact Va|]. constructor; [exact Vf|]. apply Forall_app. split; [exact Vr|constructor; [exact Va|constructor]].
    + intros v Iv. apply CR. cbn [rev app] in Iv. destruct Iv as [<-|Iv]; [apply Ra; reflexivity|].
      apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
      destruct Iv as [(_ & ->)|[->|Iv]]; [apply Ra; reflexivity|exact Rf|apply Rk; exact Iv].
    + apply cdom_incl. apply atoms_tail.
    + nonupd2.
  - (* OPletbind *)
    step_unfold Hs. injection Hs as <-.
    apply (ai_same_stack c (mkistate (OPletbind na A :: k) a fn rho stk ea h) h k a fn (a :: rho) ea AI G).
    + constructor; [exact Va|]. constructor; [exact Vf|]. constructor; [exact Va|exact Vr].
    + intros v Iv. apply CR. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
      destruct Iv as [(_ & ->)|[->|Iv]]; [apply Ra; reflexivity|exact Rf|].
      apply lenv_cons in Iv as [(_ & ->)|Iv]; [apply Ra; reflexivity|].
      apply Rk. cbn [kfv opf]. apply (lenv_mono (unshift 1 (kfv k))); [intros x Ix; apply in_or_app; right; exact Ix|exact Iv].
    + apply cdom_incl. apply atoms_tail.
    + nonupd.
  - (* OPunbind *)
    step_unfold Hs. destruct (idrop j rho) as [rho'|] eqn:Ed; [|discriminate]. injection Hs as <-.
    apply (ai_same_stack c (mkistate (OPunbind j :: k) a fn rho stk ea h) h k a fn rho' ea AI G).
    + constructor; [exact Va|]. constructor; [exact Vf|]. apply Forall_forall. intros v Iv.
      rewrite Forall_forall in Vr. exact (Vr v (In_idrop _ _ _ _ _ Ed Iv)).
    + intros v Iv. apply CR. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
      destruct Iv as [(_ & ->)|[->|Iv]]; [apply Ra; reflexivity|exact Rf|].
      apply Rk. exact (lenv_drop _ _ _ _ _ Ed Iv).
    + apply cdom_incl. apply atoms_tail.
    + nonupd.
  - (* OPpushretaddr *)
    step_unfold Hs. injection Hs as <-.
    assert (N1 : forall kk, resume <> OPupdate :: kk).
    { intros kk E. subst resume. cbn [code_ok] in Hc. inversion Hc; subst.
      match goal with H : wfc _ _ (OPupdate :: _) |- _ => inversion H end. }
    destruct (push_frame_ok c h _ (code_atoms (OPpushretaddr resume :: k)) stk resume fn rho ea U B N1) as (U1 & B1).
    + intros v [<-|Iv]; [exact Rf|]. apply Rk. rewrite kfv_pushret.
      apply (lenv_mono (kfv resume)); [apply incl_appl, incl_refl|exact Iv].
    + rewrite atoms_pushret. apply incl_appl, incl_refl.
    + change (mkistate k a fn rho (Sframe resume fn rho ea :: stk) 0 h) with
             (mkistate k a fn rho (map Sarg [] ++ Sframe resume fn rho ea :: stk) 0 h).
      assert (VS : Forall (valloc h) (stack_vals (Sframe resume fn rho ea :: stk))).
      { rewrite stack_vals_frame. constructor; [exact Vf|]. apply Forall_app. split; [exact Vr|exact Vs]. }
      apply (ai_top c h _ _ (Sframe resume fn rho ea :: stk) h k a fn rho [] 0 Hh G VS U1 B1).
      * rewrite app_nil_r. constructor; [exact Va|constructor; [exact Vf|exact Vr]].
      * intros v Iv. cbn [rev app] in Iv. apply cv_root; [exact AI|exact G|].
        apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
        destruct Iv as [(Er & ->)|[->|Iv]]; [apply Ra; exact Er|exact Rf|].
        apply Rk. rewrite kfv_pushret. apply (lenv_mono (kfv k)); [apply incl_appr, incl_refl|exact Iv].
      * apply cdom_incl. rewrite atoms_pushret. apply incl_appr, incl_refl.
      * nonupd2.
  - (* OPapply *)
    step_unfold Hs. destruct (il_is_thunk h a).
    + apply (ai_force c _ [] stk a (OPapply n :: k) s' AI Hf eq_refl);
        [apply CR; apply Ra; reflexivity|intros kk E; discriminate|apply incl_refl|apply incl_refl|exact Hs].
    + eapply (ai_enter c h _ _ [] stk a _ s' G Vs U B); [apply CR; apply Ra; reflexivity|intros u []|exact Hs].
  - (* OPapplyn *)
    step_unfold Hs. destruct (il_is_thunk h a).
    + apply (ai_force c _ [] stk a (OPapplyn n :: k) s' AI Hf eq_refl);
        [apply CR; apply Ra; reflexivity|intros kk E; discriminate|apply incl_refl|apply incl_refl|exact Hs].
    + destruct (dstate_applyn_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Hd) as (vs & stk0 & -> & Hl).
      rewrite <- Hl, <- (length_map Sarg vs), itake_app, idrop_app in Hs.
      pose proof U as U0. apply uok_args in U0. pose proof B as B0. apply upd_below_args in B0.
      rewrite stack_vals_args in Vs. apply Forall_app in Vs as (Vvs & Vs0).
      assert (N : forall kk, k <> OPupdate :: kk) by nonupd.
      destruct (push_frame_ok c h _ _ stk0 k fn rho ea U0 B0 N) as (U1 & B1).
      * intros v [<-|Iv]; apply In_rev_app_r; [exact Rf|apply Rk; exact Iv].
      * apply atoms_tail.
      * eapply (ai_enter c h _ _ vs (Sframe k fn rho ea :: stk0) a _ s' G); [ |exact U1|exact B1| | |exact Hs].
        -- rewrite stack_vals_frame. constructor; [exact Vf|]. apply Forall_app. split; [exact Vr|exact Vs0].
        -- apply cv_self; [exact G|exact Hh|apply In_rev_app_r; apply Ra; reflexivity|exact Va].
        -- intros u Iu. apply cv_self; [exact G|exact Hh|apply In_rev_app_l; exact Iu|].
           rewrite Forall_forall in Vvs. exact (Vvs u Iu).
  - (* OPappterm *)
    step_unfold Hs. destruct (il_is_thunk h a).
    + apply (ai_force c _ [] stk a (OPappterm n :: k) s' AI Hf eq_refl);
        [apply CR; apply Ra; reflexivity|intros kk E; discriminate|apply incl_refl|apply incl_refl|exact Hs].
    + eapply (ai_enter c h _ _ [] stk a _ s' G Vs U B); [apply CR; apply Ra; reflexivity|intros u []|exact Hs].
  - (* OPreturn *)
    step_unfold Hs. destruct (Nat.ltb 0 ea).
    + destruct (il_is_thunk h a).
      * apply (ai_force c _ [] stk a (OPreturn :: nil) s' AI Hf eq_refl);
          [apply CR; apply Ra; reflexivity|intros kk E; discriminate|intros x Ix; destruct Ix|intros x Ix; destruct Ix|exact Hs].
      * eapply (ai_enter c h _ _ [] stk a _ s' G Vs U B); [apply CR; apply Ra; reflexivity|intros u []|exact Hs].
    + destruct stk as [|[v|code f e n0] tl]; try discriminate. injection Hs as <-.
      unfold stk_ok in Hst. cbn [is_code is_heap is_stack] in Hst.
      apply (ai_pop c _ [] code f e n0 tl h a AI eq_refl G (frame_upd c h [] code f e n0 tl Hst)).
      apply CR. apply Ra. reflexivity.
  - (* OPjump *)
    step_unfold Hs. destruct (Nat.ltb 0 ea).
    + destruct (il_is_thunk h a).
      * apply (ai_force c _ [] stk a (OPreturn :: nil) s' AI Hf eq_refl);
          [apply CR; apply Ra; reflexivity|intros kk E; discriminate|intros x Ix; destruct Ix|intros x Ix; destruct Ix|exact Hs].
      * eapply (ai_enter c h _ _ [] stk a _ s' G Vs U B); [apply CR; apply Ra; reflexivity|intros u []|exact Hs].
    + destruct stk as [|[v|code f e n0] tl]; try discriminate. injection Hs as <-.
      unfold stk_ok in Hst. cbn [is_code is_heap is_stack] in Hst.
      apply (ai_pop c _ [] code f e n0 tl h a AI eq_refl G (frame_upd c h [] code f e n0 tl Hst)).
      apply CR. apply Ra. reflexivity.
  - (* OPgrab *)
    step_unfold Hs. pose proof Hc as Hc'. cbn [code_ok] in Hc'. destruct Hc' as (_ & Ek & _).
    unfold stk_ok in Hst. cbn [is_code is_heap is_stack] in Hst.
    assert (Pop : forall o vs code f e n0 tl l h2, stk = map Sarg vs ++ Sframe code f e n0 :: tl ->
              ih_alloc h o = (l, h2) -> Forall (valloc h) (ovals o) ->
              (forall u, In u (lvals o) -> u = fn \/ In u vs) -> obj_atoms o = [] ->
              ainv c (mkistate code (Vblk l) f e tl n0 h2)).
    { intros o vs code f e n0 tl l h2 Es Ea Vo Io Ao.
      apply (ai_accu_return c (mkistate (OPgrab t skip :: k) a fn rho stk ea h) h vs code f e n0 tl o l h2 AI G Hst Es Ea Vo).
      - intros u Iu. apply cv_self; [exact G|exact Hh| |].
        + destruct (Io u Iu) as [->|Iu']; [apply In_rev_app_r; exact Rf|apply In_rev_app_l; exact Iu'].
        + rewrite Forall_forall in Vo. exact (Vo u (lvals_sub _ _ Iu)).
      - rewrite Ao. intros m _ _. constructor. }
    assert (Ret : forall o, (forall vs, Forall (valloc h) (fn :: vs) -> Forall (valloc h) (ovals (o vs))) ->
              (forall vs u, In u (lvals (o vs)) -> u = fn \/ In u vs) -> (forall vs, obj_atoms (o vs) = []) ->
              match stack_args stk (S ea), idrop (S ea) stk with
              | Some vs, Some rest => let (l, h') := ih_alloc h (o vs) in
                  match rest with Sframe code f e n :: tl => Some (IRunning (mkistate code (Vblk l) f e tl n h')) | _ => None end
              | _, _ => None end = Some (IRunning s') -> ainv c s').
    { intros o Vo Io Ao E. destruct (stack_args stk (S ea)) as [vs|] eqn:E1; [|discriminate].
      destruct (idrop (S ea) stk) as [rest|] eqn:E2; [|discriminate].
      destruct (ih_alloc h (o vs)) as [l h2] eqn:Ea. destruct rest as [|[x|code f e n0] tl]; try discriminate.
      injection E as <-. destruct (stack_args_split _ _ _ _ E1 E2) as (Es & _).
      assert (Vvs : Forall (valloc h) vs) by (rewrite Es, stack_vals_args in Vs; apply Forall_app in Vs; exact (proj1 Vs)).
      exact (Pop (o vs) vs code f e n0 tl l h2 Es Ea (Vo vs (Forall_cons _ Vf Vvs)) (Io vs) (Ao vs)). }
    destruct (Nat.eqb (nest_arity t) 0 || f_beta F).
    + destruct (Nat.leb (nest_arity t) (S ea)).
      * destruct (stack_args stk (nest_arity t)) as [args|] eqn:E1; [|discriminate].
        destruct (idrop (nest_arity t) stk) as [rest|] eqn:E2; [|discriminate]. injection Hs as <-.
        destruct (stack_args_split _ _ _ _ E1 E2) as (Es & Hl). subst stk.
        pose proof U as U0. apply uok_args in U0. pose proof B as B0. apply upd_below_args in B0.
        rewrite stack_vals_args in Vs. apply Forall_app in Vs as (Vargs & Vs0).
        change (mkistate k a fn (rev args ++ rho) rest (ea + 1 - nest_arity t) h) with
               (mkistate k a fn (rev args ++ rho) (map Sarg [] ++ rest) (ea + 1 - nest_arity t) h).
        apply (ai_top c h _ _ rest h k a fn (rev args ++ rho) [] _ Hh G Vs0 U0 B0).
        -- rewrite app_nil_r. constructor; [exact Va|]. constructor; [exact Vf|].
           apply Forall_app. split; [apply Forall_rev; exact Vargs|exact Vr].
        -- intros v Iv. cbn [rev app] in Iv. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
           apply (cv_A c (mkistate (OPgrab t skip :: k) a fn rho (map Sarg args ++ rest) ea h) args rest h v AI eq_refl G).
           destruct Iv as [(_ & ->)|[->|Iv]]; [apply In_rev_app_r; apply Ra; reflexivity|apply In_rev_app_r; exact Rf|].
           apply lenv_app in Iv as [Iv|Iv]; [apply in_or_app; left; exact Iv|].
           apply In_rev_app_r. apply Rk. cbn [kfv opf]. rewrite length_rev, Hl in Iv.
           apply (lenv_mono (unshift (nest_arity t) (kfv k))); [intros x Ix; apply in_or_app; right; exact Ix|exact Iv].
        -- apply cdom_incl. apply atoms_tail.
        -- intros kk l E. rewrite Ek in E. discriminate.
      * apply (Ret (fun vs => Opap fn vs skip)); [intros vs Vv; exact Vv| |intros; reflexivity|exact Hs].
        intros vs u [<-|Iu]; [left; reflexivity|right; exact Iu].
    + apply (Ret (fun vs => Oaccu (Aclos fn) vs)); [intros vs Vv; exact Vv| |intros; reflexivity|exact Hs].
      intros vs u [<-|Iu]; [left; reflexivity|right; exact Iu].
  - (* OPgrabrec *)
    rewrite istep_grabrec in Hs. cbv zeta in Hs.
    unfold stk_ok in Hst. cbn [is_code is_heap is_stack] in Hst.
    destruct (f_fix F && Nat.leb r ea) eqn:Efx.
    + destruct (stack_val stk r) as [v0|] eqn:Ev0; [|discriminate].
      destruct (il_is_thunk h v0) eqn:Et.
      * destruct (il_read_through (il_rt_fuel h) h v0) as [w|] eqn:Erw; [|discriminate].
        destruct (ireplace r (Sarg w) stk) as [stk2|] eqn:Erep; [|discriminate].
        destruct (dstate_grabrec_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd) as (vs & stk0 & -> & Hl).
        apply andb_prop in Efx as (_ & Hr). apply Nat.leb_le in Hr.
        rewrite (stack_val_args vs stk0 r ltac:(lia)) in Ev0.
        rewrite (ireplace_args vs stk0 r w ltac:(lia)) in Erep. injection Erep as <-.
        assert (Iv0 : In v0 vs) by exact (In_inth _ _ _ _ Ev0).
        rewrite stack_vals_args in Vs. apply Forall_app in Vs as (Vvs & Vs0).
        assert (Vv0 : valloc h v0) by (rewrite Forall_forall in Vvs; auto).
        assert (Vw : valloc h w) by exact (valloc_read_through h _ v0 w Hh Vv0 Erw).
        pose proof U as U0. apply uok_args in U0. pose proof B as B0. apply upd_below_args in B0.
        assert (AI2 : ainv c (mkistate (OPgrabrec r t :: k) a fn rho (map Sarg (lreplace r w vs) ++ stk0) ea h)).
        { apply (ai_top c h _ _ stk0 h (OPgrabrec r t :: k) a fn rho (lreplace r w vs) ea Hh G Vs0 U0 B0).
          - constructor; [exact Va|]. constructor; [exact Vf|]. apply Forall_app. split; [exact Vr|].
            apply Forall_forall. intros x Ix. destruct (In_lreplace _ _ _ _ _ Ix) as [->|Ix']; [exact Vw|].
            rewrite Forall_forall in Vvs. exact (Vvs x Ix').
          - intros x Ix. apply in_app_or in Ix as [Ix|Ix].
            + rewrite In_rev' in Ix. destruct (In_lreplace _ _ _ _ _ Ix) as [->|Ix'].
              * apply (cv_reach c h h _ _ _ v0 w Vw); [intros y Ry; exact (read_through_reach h _ v0 w y Erw Ry)|].
                apply (cv_A c _ vs stk0 h v0 AI eq_refl G). apply In_rev_app_l. exact Iv0.
              * apply (cv_A c _ vs stk0 h x AI eq_refl G). apply In_rev_app_l. exact Ix'.
            + apply (cv_A c _ vs stk0 h x AI eq_refl G). apply In_rev_app_r. exact Ix.
          - apply cdom_incl. apply incl_refl.
          - intros kk l E; discriminate. }
        destruct (il_is_thunk h w).
        -- apply (ai_force c _ (lreplace r w vs) stk0 w (OPgrabrec r t :: k) s' AI2 Hf eq_refl);
             [|intros kk E; discriminate|apply incl_refl|apply incl_refl|exact Hs].
           apply (cv_A c _ (lreplace r w vs) stk0 h w AI2 eq_refl G). apply In_rev_app_l.
           apply In_lreplace_self. lia.
        -- apply (grabrec_body_ainv F c r t k a fn rho _ ea h s' AI2 Hf); [|exact Hc|exact Hs].
           apply stack_ok_args. apply stack_ok_args in Hst. exact Hst.
      * exact (grabrec_body_ainv F c r t k a fn rho stk ea h s' AI Hf Hst Hc Hs).
    + exact (grabrec_body_ainv F c r t k a fn rho stk ea h s' AI Hf Hst Hc Hs).
  - (* OPrestart *)
    step_unfold Hs.
    destruct (deref h fn) as [o|] eqn:Ed; [|discriminate].
    destruct o as [| f args skip| | | | |]; try discriminate.
    destruct (prologue h f) as [[code rho']|] eqn:P; [|discriminate]. injection Hs as <-.
    assert (Cfn := CR fn Rf).
    assert (Cf : cv c h (roots (mkistate (OPrestart :: k) a fn rho stk ea h)) (code_atoms (OPrestart :: k)) (upd_locs stk) h f)
      by (apply (cv_deref c h h _ _ _ fn _ f G Ed); [left; reflexivity|exact Cfn]).
    assert (Cargs : forall u, In u args -> cv c h (roots (mkistate (OPrestart :: k) a fn rho stk ea h)) (code_atoms (OPrestart :: k)) (upd_locs stk) h u)
      by (intros u Iu; apply (cv_deref c h h _ _ _ fn _ u G Ed); [right; exact Iu|exact Cfn]).
    assert (Hcode : incl (kfv (if skip then match code with _ :: tl => tl | nil => nil end else code)) (kfv code) /\
                    incl (code_atoms (if skip then match code with _ :: tl => tl | nil => nil end else code)) (code_atoms code) /\
                    forall kk, (if skip then match code with _ :: tl => tl | nil => nil end else code) <> OPupdate :: kk).
    { destruct (prologue_nonupd h f code rho' P) as (N0 & N1). destruct skip.
      - destruct (deref_vloc h fn _ Ed) as (lf & Elf & Glf). pose proof (Hhw lf _ Glf) as Ow. cbn [ohwf] in Ow.
        destruct Ow as [(E0 & _)|(l0 & i0 & mfix & rho0 & d & -> & Gl0 & Ei & _)]; [discriminate|].
        unfold prologue in P. rewrite Gl0, Ei in P. injection P as <- <-.
        split; [|split; [|exact N1]].
        + apply kfv_tail. exact I.
        + apply atoms_tail.
      - split; [apply incl_refl|]. split; [apply incl_refl|exact N0]. }
    destruct Hcode as (Kc & Ac & Nc).
    apply (ai_top c h _ _ stk h _ a f rho' args (ea + length args) Hh G Vs U B).
    + constructor; [exact Va|]. constructor; [exact (proj1 Cf)|]. apply Forall_app. split.
      * exact (valloc_prologue h f code rho' Hh (proj1 Cf) P).
      * apply Forall_forall. intros u Iu. exact (proj1 (Cargs u Iu)).
    + intros v Iv. apply in_app_or in Iv as [Iv|Iv]; [rewrite In_rev' in Iv; exact (Cargs v Iv)|].
      apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
      destruct Iv as [(_ & ->)|[->|Iv]]; [apply CR; apply Ra; reflexivity|exact Cf|].
      apply (cv_reach c h h _ _ _ f v).
      * pose proof (valloc_prologue h f code rho' Hh (proj1 Cf) P) as Vp. rewrite Forall_forall in Vp.
        exact (Vp v (lenv_sub _ _ _ Iv)).
      * intros y Ry. exact (prologue_reach h f code rho' v y P (lenv_mono _ _ _ Kc _ Iv) Ry).
      * exact Cf.
    + destruct (prologue_atoms h f code rho' P) as (l & o & El & Gl & Il).
      apply (cdom_obj c h _ _ _ h f l o G Cf El Gl). intros g Ig. apply Il. apply Ac. exact Ig.
    + intros kk l E. exfalso. exact (Nc kk E).

  - (* OPclosure *)
    step_unfold Hs. destruct (ih_alloc h (Oclos t rho)) as [l h1] eqn:Ea. injection Hs as <-.
    apply (ai_alloc_next c _ _ l h1 (Vblk l) k AI Hf Ea eq_refl).
    + exact Vr.
    + intros u Iu. apply Rk. cbn [kfv opf]. apply (lenv_mono (fvs 0 t)); [apply incl_appl, incl_refl|exact Iu].
    + cbn [is_code]. rewrite code_atoms_cons. apply incl_appl, incl_refl.
    + apply Kt. exact I.
    + apply atoms_tail.
    + nonupd.
  - (* OPclosurerec *)
    step_unfold Hs. destruct (ih_alloc h (Ofix mfix rho)) as [l h1] eqn:Ea. injection Hs as <-.
    apply (ai_alloc_next c _ _ l h1 (Vfixc l i) k AI Hf Ea eq_refl).
    + exact Vr.
    + intros u Iu. apply Rk. cbn [kfv opf lvals fvs] in Iu |- *.
      apply (lenv_mono (flat_map (fun d => fvs 0 (fd_type d) ++ fvs (length mfix + 0) (fd_body d)) mfix));
        [apply incl_appl, incl_refl|exact Iu].
    + cbn [is_code]. rewrite code_atoms_cons. cbn [opa obj_atoms atoms_of]. apply incl_appl, incl_refl.
    + apply Kt. exact I.
    + apply atoms_tail.
    + nonupd.
  - (* OPctor *)
    step_unfold Hs. destruct (ih_alloc h (Oaccu (Actor r) nil)) as [l h1] eqn:Ea. injection Hs as <-.
    apply (ai_alloc_next c _ _ l h1 (Vblk l) k AI Hf Ea eq_refl).
    + constructor.
    + intros u [].
    + intros g [].
    + apply Kt. exact I.
    + apply atoms_tail.
    + nonupd.
  - (* OPmakeblock *)
    step_unfold Hs.
    assert (Push : forall vs stk0 o l h1, stk = map Sarg vs ++ stk0 -> ih_alloc h o = (l, h1) ->
              Forall (valloc h) (ovals o) ->
              (forall u, In u (lvals o) -> In u (rev vs ++ roots (mkistate (OPmakeblock r pars sz :: k) a fn rho stk ea h))) ->
              incl (obj_atoms o) (code_atoms (OPmakeblock r pars sz :: k)) ->
              ainv c (mkistate k (Vblk l) fn rho stk0 ea h1)).
    { intros vs stk0 o l h1 Es Ea Vo Io Ao.
      pose proof U as U0. rewrite Es in U0. apply uok_args in U0. pose proof B as B0. rewrite Es in B0. apply upd_below_args in B0.
      pose proof Vs as Vs1. rewrite Es, stack_vals_args in Vs1. apply Forall_app in Vs1 as (_ & Vs0).
      assert (HU0 : forall x, In x (upd_locs stk0) -> ih_get h x <> None) by (intros x Ix; apply HU; rewrite Es, upd_locs_args; exact Ix).
      destruct (cv_new c h h (rev vs ++ roots (mkistate (OPmakeblock r pars sz :: k) a fn rho stk ea h)) (code_atoms (OPmakeblock r pars sz :: k)) (upd_locs stk0) o l h1 (Vblk l) G HU0 Vo) as (G1 & Cl);
        [intros u Iu; exact (cv_A c _ vs stk0 h u AI Es G (Io u Iu) _ _)|apply cdom_incl; exact Ao|exact Ea|reflexivity|].
      assert (S1 : hsub h h1) by exact (hg_sub _ _ _ G1).
      change (mkistate k (Vblk l) fn rho stk0 ea h1) with (mkistate k (Vblk l) fn rho (map Sarg [] ++ stk0) ea h1).
      apply (ai_top c h _ _ stk0 h1 k (Vblk l) fn rho [] ea Hh G1 Vs0 U0 B0).
      - rewrite app_nil_r. constructor; [exact (proj1 Cl)|]. constructor; [exact (valloc_ext _ _ S1 _ Vf)|].
        eapply Forall_impl; [|exact Vr]. exact (valloc_ext _ _ S1).
      - intros v Iv. cbn [rev app] in Iv. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
        destruct Iv as [(_ & ->)|[->|Iv]]; [exact Cl|apply (cv_A c _ vs stk0 h1 fn AI Es G1); apply In_rev_app_r; exact Rf|].
        apply (cv_A c _ vs stk0 h1 v AI Es G1). apply In_rev_app_r. apply Rk. exact (lenv_mono _ _ _ (Kt (OPmakeblock r pars sz) I) _ Iv).
      - apply cdom_incl. apply atoms_tail.
      - nonupd2. }
    destruct (Nat.eqb sz 0) eqn:Esz.
    + destruct (ih_alloc h (Oblock r pars rho nil)) as [l h1] eqn:Ea. injection Hs as <-.
      apply (Push [] stk _ l h1 eq_refl Ea).
      * cbn [ovals]. rewrite app_nil_r. exact Vr.
      * intros u Iu. cbn [lvals] in Iu. rewrite app_nil_r in Iu. apply Rk. cbn [kfv opf].
        apply (lenv_mono (flat_map (fvs 0) pars)); [apply incl_appl, incl_refl|exact Iu].
      * rewrite code_atoms_cons. apply incl_appl, incl_refl.
    + destruct (stack_args stk (sz - 1)) as [vs|] eqn:E1; [|discriminate].
      destruct (idrop (sz - 1) stk) as [stk'|] eqn:E2; [|discriminate].
      destruct (ih_alloc h (Oblock r pars rho (a :: vs))) as [l h1] eqn:Ea. injection Hs as <-.
      destruct (stack_args_split _ _ _ _ E1 E2) as (Es & _).
      destruct sz as [|sz']; [discriminate|].
      apply (Push vs stk' _ l h1 Es Ea).
      * cbn [ovals]. apply Forall_app. split; [exact Vr|]. constructor; [exact Va|].
        rewrite Es, stack_vals_args in Vs. apply Forall_app in Vs. exact (proj1 Vs).
      * intros u Iu. cbn [lvals] in Iu. apply in_app_or in Iu as [Iu|[<-|Iu]].
        -- apply In_rev_app_r. apply Rk. cbn [kfv opf].
           apply (lenv_mono (flat_map (fvs 0) pars)); [apply incl_appl, incl_refl|exact Iu].
        -- apply In_rev_app_r. apply Ra. reflexivity.
        -- apply In_rev_app_l. exact Iu.
      * rewrite code_atoms_cons. apply incl_appl, incl_refl.
  - (* OPmakeprod *)
    step_unfold Hs. destruct stk as [|[vB|? ? ? ?] stk']; try discriminate.
    destruct (ih_alloc h (Oprod na a vB)) as [l h1] eqn:Ea. injection Hs as <-.
    assert (Es : Sarg vB :: stk' = map Sarg [vB] ++ stk') by reflexivity.
    pose proof U as U0. rewrite Es in U0. apply uok_args in U0. pose proof B as B0. rewrite Es in B0. apply upd_below_args in B0.
    pose proof Vs as Vs1. rewrite Es, stack_vals_args in Vs1. apply Forall_app in Vs1 as (VvB & Vs0).
    assert (HU0 : forall x, In x (upd_locs stk') -> ih_get h x <> None) by (intros x Ix; apply HU; exact Ix).
    destruct (cv_new c h h (rev [vB] ++ roots (mkistate (OPmakeprod na :: k) a fn rho (Sarg vB :: stk') ea h)) (code_atoms (OPmakeprod na :: k)) (upd_locs stk') (Oprod na a vB) l h1 (Vblk l) G HU0) as (G1 & Cl);
      [| |intros m _ _; constructor|exact Ea|reflexivity|].
    + constructor; [exact Va|exact VvB].
    + intros u Iu. apply (cv_A c _ [vB] stk' h u AI Es G). cbn [lvals ovals] in Iu.
      destruct Iu as [<-|[<-|[]]]; [apply In_rev_app_r; apply Ra; reflexivity|apply In_rev_app_l; left; reflexivity].
    + assert (S1 : hsub h h1) by exact (hg_sub _ _ _ G1).
      change (mkistate k (Vblk l) fn rho stk' ea h1) with (mkistate k (Vblk l) fn rho (map Sarg [] ++ stk') ea h1).
      apply (ai_top c h _ _ stk' h1 k (Vblk l) fn rho [] ea Hh G1 Vs0 U0 B0).
      * rewrite app_nil_r. constructor; [exact (proj1 Cl)|]. constructor; [exact (valloc_ext _ _ S1 _ Vf)|].
        eapply Forall_impl; [|exact Vr]. exact (valloc_ext _ _ S1).
      * intros v Iv. cbn [rev app] in Iv. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
        destruct Iv as [(_ & ->)|[->|Iv]]; [exact Cl|apply (cv_A c _ [vB] stk' h1 fn AI Es G1); apply In_rev_app_r; exact Rf|].
        apply (cv_A c _ [vB] stk' h1 v AI Es G1). apply In_rev_app_r. apply Rk. exact (lenv_mono _ _ _ (Kt (OPmakeprod na) I) _ Iv).
      * apply cdom_incl. apply atoms_tail.
      * nonupd2.
  - (* OPbindfields *)
    step_unfold Hs.
    destruct (ctor_args_from h (ci_npar_i ci) a) as [[fields h1]|] eqn:Ec; [|discriminate].
    assert (Ca := CR a (Ra eq_refl)).
    destruct (cv_ctor_args_from c h _ _ _ h a _ fields h1 G HU Ca Ec) as (G1 & S1 & Cfs).
    destruct (dstate_bindfields_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd) as (r0 & args & Da & Hl).
    pose proof (ctor_args_from_length glob h a r0 args _ fields h1 Da Ec) as Lf.
    assert (Cpar : exists parv h2,
              (if has_let ctx then ih_allocs h1 (map (fun p => Othunk None None p rho) pars) else ([], h1)) = (parv, h2) /\
              hgood c h h2 /\ hsub h1 h2 /\
              forall v, In v parv -> cv c h (roots (mkistate (OPbindfields ci pars ctx :: k) a fn rho stk ea h))
                                        (code_atoms (OPbindfields ci pars ctx :: k)) (upd_locs stk) h2 v).
    { destruct (has_let ctx).
      - destruct (ih_allocs h1 (map (fun p => Othunk None None p rho) pars)) as [parv h2] eqn:Ea.
        exists parv, h2. split; [reflexivity|].
        apply (cv_allocs c h _ _ _ (map (fun p => Othunk None None p rho) pars) h1 parv h2 G1 HU); [|exact Ea].
        intros o Io. apply in_map_iff in Io as (p & <- & Ip). split; [|split].
        + eapply Forall_impl; [|exact Vr]. exact (valloc_ext _ _ S1).
        + intros u Iu. apply (cv_root c _ h1 u AI G1). apply Rk. cbn [kfv opf].
          apply (lenv_mono (flat_map (fvs 0) pars)); [apply incl_appl, incl_refl|].
          exact (In_lenv_flat pars p rho u Ip Iu).
        + apply cdom_incl. intros g Ig. rewrite code_atoms_cons. apply in_or_app. left. cbn [opa atoms_of].
          apply in_or_app. left. apply in_flat_map. eauto.
      - exists [], h1. split; [reflexivity|]. split; [exact G1|]. split; [apply hsub_refl|]. intros v []. }
    destruct Cpar as (parv & h2 & Ep & G2 & S2 & Cp). rewrite Ep in Hs. cbv beta iota in Hs.
    destruct (bind_ctx h2 parv (map snd ctx) (rev fields)) as [sv h3] eqn:Eb. injection Hs as <-.
    destruct (cv_bind_ctx c h _ _ _ (map snd ctx) h2 parv (rev fields) sv h3 G2 HU Cp) as (G3 & S3 & Cs).
    + intros u Iu. rewrite In_rev' in Iu. exact (cv_lift c h h1 h2 _ _ _ u G1 S2 (Cfs u Iu)).
    + intros b Ib. apply in_map_iff in Ib as ([na ob] & Eo & Ictx). cbn in Eo. subst ob.
      apply cdom_incl. intros g Ig. rewrite code_atoms_cons. apply in_or_app. left. cbn [opa atoms_of].
      rewrite !in_app_iff. right. right. right. apply in_flat_map. exists (ctx, Ictor 0). split; [left; reflexivity|].
      apply in_app_iff. left. apply in_flat_map. exists (na, Some b). split; [exact Ictx|exact Ig].
    + exact Eb.
    + assert (Lsv : length sv = length ctx).
      { rewrite (bind_ctx_length _ _ _ _ _ _ Eb); [apply length_map|].
        rewrite <- iassum_nassum_o, length_rev, Lf, Hl. lia. }
      assert (S13 : hsub h h3) by exact (hg_sub _ _ _ G3).
      apply (ai_same_stack c _ h3 k a fn (sv ++ rho) ea AI G3).
      * constructor; [exact (valloc_ext _ _ S13 _ Va)|]. constructor; [exact (valloc_ext _ _ S13 _ Vf)|].
        apply Forall_app. split; [apply Forall_forall; intros u Iu; exact (proj1 (Cs u Iu))|].
        eapply Forall_impl; [|exact Vr]. exact (valloc_ext _ _ S13).
      * intros v Iv. apply roots_inv in Iv. cbn [is_code is_accu is_fn is_env] in Iv.
        destruct Iv as [(_ & ->)|[->|Iv]].
        -- apply (cv_root c _ h3 a AI G3). apply Ra. reflexivity.
        -- exact (cv_root c _ h3 fn AI G3 Rf _ _).
        -- apply lenv_app in Iv as [Iv|Iv]; [exact (Cs v Iv)|].
           apply (cv_root c _ h3 v AI G3). apply Rk. cbn [kfv opf]. rewrite Lsv in Iv.
           apply (lenv_mono (unshift (length ctx) (kfv k))); [apply incl_appr, incl_refl|exact Iv].
      * apply cdom_incl. apply atoms_tail.
      * nonupd.
  - (* OPproj *)
    step_unfold Hs. destruct (il_is_thunk h a).
    + apply (ai_force c _ [] stk a (OPproj p :: k) s' AI Hf eq_refl);
        [apply CR; apply Ra; reflexivity|intros kk E; discriminate|apply incl_refl|apply incl_refl|exact Hs].
    + assert (Fired : forall i v h1, ctor_arg h i a = Some (v, h1) -> ainv c (mkistate k v fn rho stk ea h1)).
      { intros i v h1 E. destruct (cv_ctor_arg c h _ _ _ h a i v h1 G HU (CR a (Ra eq_refl)) E) as (G1 & S1 & Cv).
        apply (ai_same_stack c (mkistate (OPproj p :: k) a fn rho stk ea h) h1 k v fn rho ea AI G1).
        - constructor; [exact (proj1 Cv)|]. constructor; [exact (valloc_ext _ _ S1 _ Vf)|].
          eapply Forall_impl; [|exact Vr]. exact (valloc_ext _ _ S1).
        - intros u Iu. apply roots_inv in Iu. cbn [is_code is_accu is_fn is_env] in Iu.
          destruct Iu as [(_ & ->)|[->|Iu]]; [exact Cv|apply (cv_root c _ h1 fn AI G1 Rf)|].
          apply (cv_root c _ h1 u AI G1). apply Rk. exact (lenv_mono _ _ _ (Kt (OPproj p) I) _ Iu).
        - apply cdom_incl. apply atoms_tail.
        - nonupd. }
      assert (St : (let (l, h') := ih_alloc h (Oaccu (Aproj p a) nil) in
                     Some (IRunning (mkistate k (Vblk l) fn rho stk ea h'))) = Some (IRunning s') -> ainv c s').
      { intros E. destruct (ih_alloc h (Oaccu (Aproj p a) nil)) as [l h1] eqn:Ea. injection E as <-.
        apply (ai_alloc_next c _ _ l h1 (Vblk l) k AI Hf Ea eq_refl).
        - constructor; [exact Va|constructor].
        - intros u Iu. cbn in Iu. destruct Iu as [<-|[]]. apply Ra. reflexivity.
        - intros g [].
        - exact (Kt (OPproj p) I).
        - apply atoms_tail.
        - nonupd. }
      destruct (f_proj F p); cbv beta iota in Hs; [|exact (St Hs)].
      destruct (ctor_view h a) as [[r0 n0]|]; cbv beta iota in Hs; [|exact (St Hs)].
      lazymatch type of Hs with context [if ?b then _ else _] => destruct b end; cbv beta iota in Hs; [|exact (St Hs)].
      lazymatch type of Hs with context [ctor_arg h ?i a] => destruct (ctor_arg h i a) as [[v h1]|] eqn:Ec end;
        cbv beta iota in Hs; [|exact (St Hs)].
      injection Hs as <-. exact (Fired _ _ _ Ec).
  - (* OPswitch *)
    step_unfold Hs. destruct (il_is_thunk h a).
    + apply (ai_force c _ [] stk a (OPswitch ci pars pr brs bk :: k) s' AI Hf eq_refl);
        [apply CR; apply Ra; reflexivity|intros kk E; discriminate|apply incl_refl|apply incl_refl|exact Hs].
    + assert (Gen : forall code', (forall kk, code' <> OPupdate :: kk) ->
                incl (kfv code') (kfv (OPswitch ci pars pr brs bk :: k)) ->
                incl (code_atoms code') (code_atoms (OPswitch ci pars pr brs bk :: k)) ->
                Some (IRunning (mkistate code' a fn rho stk ea h)) = Some (IRunning s') -> ainv c s').
      { intros code' N' Kc Ac E. injection E as <-.
        apply (ai_next c (mkistate (OPswitch ci pars pr brs bk :: k) a fn rho stk ea h) a code' AI Hf);
          [apply CR; apply Ra; reflexivity|exact Kc|exact Ac|exact N']. }
      assert (Kms : incl (kfv (OPmakeswitch ci pars pr brs :: bk)) (kfv (OPswitch ci pars pr brs bk :: k))).
      { rewrite kfv_switch. intros x Ix. cbn [kfv opf] in Ix. rewrite !in_app_iff in *. tauto. }
      assert (Ams : incl (code_atoms (OPmakeswitch ci pars pr brs :: bk)) (code_atoms (OPswitch ci pars pr brs bk :: k))).
      { rewrite atoms_switch, code_atoms_cons. cbn [opa]. intros x Ix. rewrite !in_app_iff in *. tauto. }
      assert (Kb : forall ctx b, In (ctx, b) brs ->
                incl (kfv (OPbindfields ci pars ctx :: OPeval b :: OPunbind (length ctx) :: bk)) (kfv (OPswitch ci pars pr brs bk :: k))).
      { intros ctx b Ib x Ix. rewrite kfv_switch. cbn [kfv opf] in Ix.
        rewrite in_app_iff, In_unshift, in_app_iff, in_map_iff in Ix.
        apply in_or_app. destruct Ix as [Ix|[Ix|(x0 & Ex & Ix)]].
        - left. unfold switch_code. cbn [fvs]. apply in_or_app. left. exact Ix.
        - left. unfold switch_code. cbn [fvs]. rewrite !in_app_iff. right. right. right.
          apply in_flat_map. exists (ctx, b). split; [exact Ib|]. cbn [fst snd]. rewrite Nat.add_0_r.
          apply (fvs_shift b 0 (length ctx) x). rewrite Nat.add_comm. exact Ix.
        - right. apply in_or_app. left. replace x with x0 by lia. exact Ix. }
      assert (Ab : forall ctx b, In (ctx, b) brs ->
                incl (code_atoms (OPbindfields ci pars ctx :: OPeval b :: OPunbind (length ctx) :: bk))
                     (code_atoms (OPswitch ci pars pr brs bk :: k))).
      { intros ctx b Ib x Ix. rewrite atoms_switch. rewrite !code_atoms_cons in Ix. cbn [opa atoms_of app] in Ix.
        rewrite !in_app_iff in Ix. apply in_or_app. left. apply in_or_app. unfold switch_code. cbn [atoms_of].
        assert (Hbr : forall y, In y (flat_map (fun d => match snd d with Some b0 => atoms_of b0 | None => [] end) ctx) \/
                        In y (atoms_of b) ->
                     In y (flat_map (fun br => flat_map (fun d => match snd d with Some b0 => atoms_of b0 | None => [] end) (fst br) ++ atoms_of (snd br)) brs)).
        { intros y Hy. apply in_flat_map. exists (ctx, b). split; [exact Ib|]. apply in_app_iff. exact Hy. }
        cbn [flat_map fst snd] in Ix. rewrite ?app_nil_r, ?in_app_iff in Ix.
        repeat match goal with H : _ \/ _ |- _ => destruct H as [Ix|Ix] end;
          first [ left; rewrite !in_app_iff; left; exact Ix
                | left; rewrite !in_app_iff; right; right; right; apply Hbr; left; exact Ix
                | left; rewrite !in_app_iff; right; right; right; apply Hbr; right; exact Ix
                | right; exact Ix
                | destruct Ix ]. }
      destruct (f_iota F); cbv beta iota in Hs; [|exact (Gen (OPmakeswitch ci pars pr brs :: bk) ltac:(intros kk E; discriminate) Kms Ams Hs)].
      destruct (ctor_view h a) as [[r0 n0]|]; cbv beta iota in Hs; [|exact (Gen (OPmakeswitch ci pars pr brs :: bk) ltac:(intros kk E; discriminate) Kms Ams Hs)].
      lazymatch type of Hs with context [if ?b then _ else _] => destruct b end; cbv beta iota in Hs;
        [|exact (Gen (OPmakeswitch ci pars pr brs :: bk) ltac:(intros kk E; discriminate) Kms Ams Hs)].
      lazymatch type of Hs with context [nth_error brs ?i] => destruct (nth_error brs i) as [[ctx b]|] eqn:Eb end;
        cbv beta iota in Hs; [|exact (Gen (OPmakeswitch ci pars pr brs :: bk) ltac:(intros kk E; discriminate) Kms Ams Hs)].
      lazymatch type of Hs with context [if ?b then _ else _] => destruct b end; cbv beta iota in Hs;
        [|exact (Gen (OPmakeswitch ci pars pr brs :: bk) ltac:(intros kk E; discriminate) Kms Ams Hs)].
      exact (Gen (OPbindfields ci pars ctx :: OPeval b :: OPunbind (length ctx) :: bk) ltac:(intros kk E; discriminate) (Kb ctx b (nth_error_In _ _ Eb)) (Ab ctx b (nth_error_In _ _ Eb)) Hs).
  - (* OPmakeswitch *)
    step_unfold Hs. destruct (ih_alloc h (Oaccu (Aswitch ci pars pr a brs rho) nil)) as [l h1] eqn:Ea. injection Hs as <-.
    apply (ai_alloc_next c _ _ l h1 (Vblk l) k AI Hf Ea eq_refl).
    + cbn [ovals atom_ovals]. rewrite app_nil_r. constructor; [exact Va|exact Vr].
    + intros u Iu. cbn [lvals latom] in Iu. rewrite app_nil_r in Iu. destruct Iu as [<-|Iu]; [apply Ra; reflexivity|].
      apply Rk. cbn [kfv opf]. apply (lenv_mono (fvs 0 (switch_code ci pars pr brs))); [apply incl_appl, incl_refl|exact Iu].
    + cbn [is_code]. rewrite code_atoms_cons. cbn [opa obj_atoms]. apply incl_appl, incl_refl.
    + apply Kt. exact I.
    + apply atoms_tail.
    + nonupd.
  - (* OPaccumulate *)
    step_unfold Hs. unfold stk_ok in Hst. cbn [is_code is_heap is_stack] in Hst.
    assert (Cfn := CR fn Rf).
    destruct (deref h fn) as [o|] eqn:Ed; [|discriminate].
    pose proof (valloc_deref h fn o Hh Ed) as Vo.
    destruct o as [| | | |r pars prho fs|na vA vB|a0 old]; try discriminate.
    + (* a block applied *)
      destruct (ih_allocs h (map (fun p => Othunk None None p prho) pars)) as [ths h1] eqn:Eth.
      destruct (stack_args stk (S ea)) as [vs|] eqn:E1; [|discriminate].
      destruct (idrop (S ea) stk) as [rest|] eqn:E2; [|discriminate].
      destruct (ih_alloc h1 (Oaccu (Actor r) (ths ++ fs ++ vs))) as [l h2] eqn:Ea.
      destruct rest as [|[x|code f e n0] tl]; try discriminate. injection Hs as <-.
      destruct (stack_args_split _ _ _ _ E1 E2) as (Es & _).
      assert (Vvs : Forall (valloc h) vs) by (rewrite Es, stack_vals_args in Vs; apply Forall_app in Vs; exact (proj1 Vs)).
      assert (HU' : forall x, In x (upd_locs (Sframe code f e n0 :: tl)) -> ih_get h x <> None)
        by (intros x Ix; apply HU; rewrite Es, upd_locs_args; exact Ix).
      cbn [ovals] in Vo. apply Forall_app in Vo as (Vp & Vfs).
      assert (Cf : cv c h (rev vs ++ roots (mkistate (OPaccumulate :: k) a fn rho stk ea h)) (code_atoms (OPaccumulate :: k))
                     (upd_locs (Sframe code f e n0 :: tl)) h fn)
        by (apply (cv_A c _ vs _ h fn AI Es G); apply In_rev_app_r; exact Rf).
      destruct (cv_allocs c h (rev vs ++ roots (mkistate (OPaccumulate :: k) a fn rho stk ea h)) (code_atoms (OPaccumulate :: k))
                  (upd_locs (Sframe code f e n0 :: tl)) (map (fun p => Othunk None None p prho) pars) h ths h1 G HU') as (G1 & S1 & Cths);
        [|exact Eth|].
      * intros o Io. apply in_map_iff in Io as (p & <- & Ip). split; [exact Vp|]. split.
        -- intros u Iu. apply (cv_deref c h h _ _ _ fn _ u G Ed); [|exact Cf].
           cbn [lvals]. apply in_or_app. left. exact (In_lenv_flat pars p prho u Ip Iu).
        -- apply (cdom_deref c h _ _ _ h fn _ G Cf Ed). intros g Ig. cbn [obj_atoms]. apply in_flat_map. eauto.
      * apply (ai_accu_return c _ h1 vs code f e n0 tl _ l h2 AI G1 Hst Es Ea).
        -- cbn [ovals atom_ovals app]. apply Forall_app. split; [apply Forall_forall; intros u Iu; exact (proj1 (Cths u Iu))|].
           apply Forall_app. split; eapply Forall_impl; try exact (valloc_ext _ _ S1); assumption.
        -- intros u Iu. cbn [lvals latom atom_ovals app] in Iu. apply in_app_or in Iu as [Iu|Iu]; [exact (Cths u Iu)|].
           apply (cv_lift c h h h1 _ _ _ u G S1). apply in_app_or in Iu as [Iu|Iu].
           ++ apply (cv_deref c h h _ _ _ fn _ u G Ed); [|exact Cf]. cbn [lvals]. apply in_or_app. right. exact Iu.
           ++ apply (cv_A c _ vs _ h u AI Es G). apply In_rev_app_l. exact Iu.
        -- intros m _ _. constructor.
    + (* a product applied *)
      destruct (stack_args stk (S ea)) as [vs|] eqn:E1; [|discriminate].
      destruct (idrop (S ea) stk) as [rest|] eqn:E2; [|discriminate].
      destruct (ih_alloc h (Oaccu (Aapp fn) vs)) as [l h2] eqn:Ea.
      destruct rest as [|[x|code f e n0] tl]; try discriminate. injection Hs as <-.
      destruct (stack_args_split _ _ _ _ E1 E2) as (Es & _).
      assert (Vvs : Forall (valloc h) vs) by (rewrite Es, stack_vals_args in Vs; apply Forall_app in Vs; exact (proj1 Vs)).
      assert (HU' : forall x, In x (upd_locs (Sframe code f e n0 :: tl)) -> ih_get h x <> None)
        by (intros x Ix; apply HU; rewrite Es, upd_locs_args; exact Ix).
      apply (ai_accu_return c _ h vs code f e n0 tl _ l h2 AI G Hst Es Ea).
      * constructor; [exact Vf|exact Vvs].
      * intros u Iu. apply (cv_A c _ vs _ h u AI Es G). cbn [lvals latom atom_ovals app] in Iu.
        destruct Iu as [<-|Iu]; [apply In_rev_app_r; exact Rf|apply In_rev_app_l; exact Iu].
      * intros m _ _. constructor.
    + (* an accumulator applied *)
      destruct (stack_args stk (S ea)) as [vs|] eqn:E1; [|discriminate].
      destruct (idrop (S ea) stk) as [rest|] eqn:E2; [|discriminate].
      destruct (ih_alloc h (Oaccu a0 (old ++ vs))) as [l h2] eqn:Ea.
      destruct rest as [|[x|code f e n0] tl]; try discriminate. injection Hs as <-.
      destruct (stack_args_split _ _ _ _ E1 E2) as (Es & _).
      assert (Vvs : Forall (valloc h) vs) by (rewrite Es, stack_vals_args in Vs; apply Forall_app in Vs; exact (proj1 Vs)).
      assert (HU' : forall x, In x (upd_locs (Sframe code f e n0 :: tl)) -> ih_get h x <> None)
        by (intros x Ix; apply HU; rewrite Es, upd_locs_args; exact Ix).
      assert (Cf : cv c h (rev vs ++ roots (mkistate (OPaccumulate :: k) a fn rho stk ea h)) (code_atoms (OPaccumulate :: k))
                     (upd_locs (Sframe code f e n0 :: tl)) h fn)
        by (apply (cv_A c _ vs _ h fn AI Es G); apply In_rev_app_r; exact Rf).
      apply (ai_accu_return c _ h vs code f e n0 tl _ l h2 AI G Hst Es Ea).
      * cbn [ovals] in Vo |- *. rewrite app_assoc. apply Forall_app. split; [exact Vo|exact Vvs].
      * intros u Iu. cbn [lvals] in Iu. rewrite app_assoc in Iu. apply in_app_or in Iu as [Iu|Iu].
        -- apply (cv_deref c h h _ _ _ fn _ u G Ed); [|exact Cf]. exact Iu.
        -- apply (cv_A c _ vs _ h u AI Es G). apply In_rev_app_l. exact Iu.
      * apply (cdom_deref c h _ _ _ h fn _ G Cf Ed). rewrite (obj_atoms_accu a0 (old ++ vs) old). apply incl_refl.
  - (* OPlazy *)
    step_unfold Hs. destruct (ih_alloc h (Othunk None None p rho)) as [l h1] eqn:Ea. injection Hs as <-.
    apply (ai_alloc_next c _ _ l h1 (Vblk l) k AI Hf Ea eq_refl).
    + exact Vr.
    + intros u Iu. apply Rk. cbn [kfv opf]. apply (lenv_mono (fvs 0 p)); [apply incl_appl, incl_refl|exact Iu].
    + cbn [is_code]. rewrite code_atoms_cons. apply incl_appl, incl_refl.
    + apply Kt. exact I.
    + apply atoms_tail.
    + nonupd.
  - (* OPforce *)
    step_unfold Hs. assert (N : forall kk, k <> OPupdate :: kk) by nonupd.
    destruct (il_is_thunk h a).
    + apply (ai_force c _ [] stk a k s' AI Hf eq_refl);
        [apply CR; apply Ra; reflexivity|exact N|apply incl_refl|apply atoms_tail|exact Hs].
    + injection Hs as <-. apply (ai_next c (mkistate (OPforce :: k) a fn rho stk ea h) a k AI Hf).
      * apply CR. apply Ra. reflexivity.
      * apply incl_refl.
      * apply atoms_tail.
      * exact N.
  - (* OPupdate *)
    step_unfold Hs. destruct fn as [z|z i0|]; try discriminate.
    destruct (ih_get h z) as [o|] eqn:Gz; [|discriminate]. destruct o as [| | |tg ov p e0| | |]; try discriminate.
    destruct stk as [|[x|code f e n0] tl]; try discriminate. injection Hs as <-.
    apply (ai_update c k a z rho code f e n0 tl ea h tg ov p e0 AI Gz).
    unfold stk_ok, below_upd in Hst. cbn [is_code is_heap is_fn is_stack] in Hst.
    destruct Hst as [Hs'|Hr].
    + exact (frame_upd c h [] code f e n0 tl Hs').
    + destruct Hr as ((Hrr & _) & _). destruct Hrr as (r & t & k' & -> & _). intros kk E; discriminate.
  - (* OPstop *) step_unfold Hs. discriminate.
Qed.

(** * Proofs of [ILAcyc] — part 8: runs; the read-through; the live child relation *)

Lemma ainv_init_dev : forall c t env h, heap_ok c h env -> ainv c (il_init t env h).
Proof.
  intros c t env h (Hh & Ha & Ho & Hg & Ve). constructor; cbn [is_heap is_stack is_code is_fn is_accu is_env il_init].
  - exact Hh.
  - unfold all_vals; cbn. constructor; [apply valloc_dummy|]. constructor; [apply valloc_dummy|].
    rewrite app_nil_r. exact Ve.
  - exact Ha.
  - exact Ho.
  - exact Hg.
  - exact I.
  - exact I.
  - intros k l E; discriminate.
Qed.

Lemma ainv_reaches_dev : forall F c glob s s', reaches F c s s' -> inv F c glob s -> ainv c s ->
  inv F c glob s' /\ ainv c s'.
Proof.
  intros F c glob s s' R. induction R as [s|s s1 s2 Hs R IH]; intros I A; [split; assumption|].
  apply IH; [exact (inv_step F c glob s s1 I Hs)|exact (acyc_step_dev F c glob s s1 I A Hs)].
Qed.

Lemma reachable_dev : forall F c glob t env h es s, init_ok F c glob t env h es -> heap_ok c h env ->
  reaches F c (il_init t env h) s -> inv F c glob s /\ ainv c s.
Proof.
  intros F c glob t env h es s Hi Hok R. apply (ainv_reaches_dev F c glob _ _ R).
  - exact (inv_init F c glob t env h es Hi).
  - exact (ainv_init_dev c t env h Hok).
Qed.

(** ** Chains of distinct allocated locations are short *)

Lemma nodup_alloc_length : forall h (L : list iloc), hfresh h -> NoDup L -> (forall l, In l L -> ih_get h l <> None) ->
  length L < Pos.to_nat (ih_next h).
Proof.
  intros h L Hf Nd Al.
  assert (Hin : incl (map Pos.to_nat L) (seq 1 (Pos.to_nat (ih_next h) - 1))).
  { intros n In. apply in_map_iff in In as (l & <- & Il). apply in_seq.
    destruct (ih_get h l) as [o|] eqn:G; [|exact (False_ind _ (Al l Il G))].
    pose proof (hfresh_lt h l o Hf G) as Hl. apply Pos2Nat.inj_lt in Hl. pose proof (Pos2Nat.is_pos l). lia. }
  assert (Hnd : NoDup (map Pos.to_nat L)) by (apply Injective_map_NoDup; [exact Pos2Nat.inj|exact Nd]).
  pose proof (NoDup_incl_length Hnd Hin) as Hlen. rewrite length_map, length_seq in Hlen.
  pose proof (Pos2Nat.is_pos (ih_next h)). change (@length iloc L) with (@length positive L). lia.
Qed.

(** ** The read-through *)

Section RT.
Variable h : ilheap.

Inductive rtchain : ilvalue -> list iloc -> Prop :=
| rc_nil : forall v, rtchain v []
| rc_cons : forall l tg w p rho L, ih_get h l = Some (Othunk tg (Some w) p rho) -> rtchain w L ->
    rtchain (Vblk l) (l :: L).

Lemma rt_none_chain : forall n v, il_read_through n h v = None -> exists L, rtchain v L /\ length L = n.
Proof.
  induction n as [|n IH]; intros v E; [exists []; split; [constructor|reflexivity]|].
  cbn in E. destruct v as [l|l i|]; try discriminate.
  destruct (ih_get h l) as [[| | |tg [w|] p rho| | |]|] eqn:G; try discriminate.
  destruct (IH w E) as (L & C & Hl). exists (l :: L). split; [econstructor; eauto|cbn; lia].
Qed.

Lemma rtchain_reach : forall v L, rtchain v L -> forall x, In x L -> reach h v x.
Proof.
  intros v L C. induction C as [v|l tg w p rho L G C IH]; intros x Ix; [destruct Ix|].
  destruct Ix as [<-|Ix]; [apply reach_here; reflexivity|].
  eapply reach_step; [reflexivity|exact G|left; reflexivity|exact (IH x Ix)].
Qed.

Lemma rtchain_nodup : forall v L, acyc h -> rtchain v L -> NoDup L.
Proof.
  intros v L Ha C. induction C as [v|l tg w p rho L G C IH]; constructor; [|exact IH].
  intros Il. exact (Ha l tg (Some w) p rho G w (or_introl eq_refl) (rtchain_reach w L C l Il)).
Qed.

Lemma rtchain_alloc : forall v L, rtchain v L -> forall l, In l L -> ih_get h l <> None.
Proof.
  intros v L C. induction C as [v|l0 tg w p rho L G C IH]; intros l Il; [destruct Il|].
  destruct Il as [<-|Il]; [congruence|exact (IH l Il)].
Qed.

Lemma acyc_read_through : forall v, hfresh h -> acyc h -> exists w, il_read_through (il_rt_fuel h) h v = Some w.
Proof.
  intros v Hf Ha. destruct (il_read_through (il_rt_fuel h) h v) as [w|] eqn:E; [eauto|exfalso].
  destruct (rt_none_chain _ _ E) as (L & C & Hl).
  pose proof (nodup_alloc_length h L Hf (rtchain_nodup v L Ha C) (rtchain_alloc v L C)) as Hlt.
  unfold il_rt_fuel in Hl. lia.
Qed.

End RT.

(** ** The live child relation ([lchild], stated below) *)

Definition lchild' (h : ilheap) (u v : ilvalue) : Prop :=
  exists l o, vloc v = Some l /\ ih_get h l = Some o /\ In u (lvals o).

Section Child.
Variable h : ilheap.
Hypothesis Hfo : fo h.
Hypothesis Hac : acyc h.

Lemma reach_down : forall u x, reach h u x -> forall lu, vloc u = Some lu ->
  (x <= lu)%positive \/
  (exists t tg w p rho, ih_get h t = Some (Othunk tg (Some w) p rho) /\ reach h u t /\ reach h w x).
Proof.
  intros u x R. induction R as [v l E|v l0 o w x E G I R IH]; intros lu Eu.
  - left. rewrite Eu in E. injection E as ->. apply Pos.le_refl.
  - rewrite Eu in E. injection E as <-.
    destruct (reach_vloc h w x R) as (lw & Ew).
    destruct (Hfo lu o w lw G I Ew) as [L|(tg & p & rho & ->)].
    + destruct (IH lw Ew) as [L'|(t & tg & w' & p & rho & Gt & Rt & Rp)].
      * left. apply Pos.lt_le_incl. eapply Pos.le_lt_trans; eassumption.
      * right. exists t, tg, w', p, rho. split; [exact Gt|split; [|exact Rp]].
        eapply reach_step; [exact Eu|exact G|exact I|exact Rt].
    + right. exists lu, tg, w, p, rho. split; [exact G|split; [apply reach_here; exact Eu|exact R]].
Qed.

Theorem no_cycle : forall l o y, ih_get h l = Some o -> In y (lvals o) -> ~ reach h y l.
Proof.
  intros l o y G I R.
  destruct (reach_vloc h y l R) as (ly & Ey).
  destruct (Hfo l o y ly G I Ey) as [L|(tg & p & rho & ->)].
  - destruct (reach_down y l R ly Ey) as [L'|(t & tg & w & p & rho & Gt & Rt & Rp)].
    + exact (Pos.lt_irrefl _ (Pos.le_lt_trans _ _ _ L' L)).
    + exact (Hac t tg (Some w) p rho Gt w (or_introl eq_refl) (reach_obj h w l o y t Rp G I Rt)).
  - exact (Hac l tg (Some y) p rho G y I R).
Qed.

Inductive chain : ilvalue -> list iloc -> Prop :=
| ch_nil : forall v, chain v []
| ch_cons : forall v l o x L, vloc v = Some l -> ih_get h l = Some o -> In x (lvals o) -> chain x L -> chain v (l :: L).

Lemma chain_reach : forall v L, chain v L -> forall l, In l L -> reach h v l.
Proof.
  intros v L C. induction C as [v|v l o x L E G I C IH]; intros l0 Il; [destruct Il|].
  destruct Il as [<-|Il]; [apply reach_here; exact E|].
  eapply reach_step; [exact E|exact G|exact I|exact (IH _ Il)].
Qed.

Lemma chain_nodup : forall v L, chain v L -> NoDup L.
Proof.
  intros v L C. induction C as [v|v l o x L E G I C IH]; constructor; [|exact IH].
  intros Il. exact (no_cycle l o x G I (chain_reach x L C l Il)).
Qed.

Lemma chain_alloc : forall v L l, chain v L -> In l L -> ih_get h l <> None.
Proof.
  intros v L l C. induction C as [v|v l0 o x L E G I C IH]; intros Il; [destruct Il|].
  destruct Il as [<-|Il]; [congruence|exact (IH Il)].
Qed.

Lemma acc_bound : forall n v, (forall L, chain v L -> length L < n) -> Acc (lchild' h) v.
Proof.
  induction n as [|n IH]; intros v Bd; [pose proof (Bd [] (ch_nil v)); lia|].
  constructor. intros y (l & o & E & G & I). apply IH. intros L C.
  pose proof (Bd _ (ch_cons v l o y L E G I C)). cbn [length] in *. lia.
Qed.

Hypothesis Hf : hfresh h.

Theorem lchild_acc : forall v, Acc (lchild' h) v.
Proof.
  intros v. apply (acc_bound (Pos.to_nat (ih_next h))). intros L C.
  exact (nodup_alloc_length h L Hf (chain_nodup v L C) (fun l Il => chain_alloc v L l C Il)).
Qed.

End Child.

End AcycProofs.
Import AcycProofs.

(** ** 5. Statements (M1 proof obligations; R5) *)

Section Statements.
Variables (F : flags) (c : ilconfig) (glob : nat -> il).

Theorem ainv_init : forall t env h, heap_ok c h env -> ainv c (il_init t env h).
Proof. exact (ainv_init_dev c). Qed.

Theorem acyc_step : forall s s', inv F c glob s -> ainv c s ->
  istep_opt F c s = Some (IRunning s') -> ainv c s'.
Proof. exact (acyc_step_dev F c glob). Qed.

Corollary ainv_reachable : forall t env h es s,
  init_ok F c glob t env h es -> heap_ok c h env -> reaches F c (il_init t env h) s -> ainv c s.
Proof. intros t env h es s Hi Hok R. exact (proj2 (reachable_dev F c glob t env h es s Hi Hok R)). Qed.

(** On a reachable state no read-through runs out of fuel. *)
Corollary reachable_read_through : forall t env h es s v,
  init_ok F c glob t env h es -> heap_ok c h env -> reaches F c (il_init t env h) s ->
  valloc (is_heap s) v -> exists w, il_read_through (il_rt_fuel (is_heap s)) (is_heap s) v = Some w.
Proof.
  intros t env h es s v Hi Hok R _. destruct (reachable_dev F c glob t env h es s Hi Hok R) as (I & A).
  exact (acyc_read_through (is_heap s) v (wfh_fresh _ _ _ _ (inv_wfh _ _ _ _ I)) (ai_acyc _ _ A)).
Qed.

(** [ILChildAcc.lchild_acc]: the live child relation is well-founded on
    every reachable heap (the readback's measure, M2). *)
Definition lchild (h : ilheap) (u v : ilvalue) : Prop :=
  exists l o, vloc v = Some l /\ ih_get h l = Some o /\ In u (lvals o).

Theorem run_lchild_acc : forall t env h es s,
  init_ok F c glob t env h es -> heap_ok c h env -> reaches F c (il_init t env h) s ->
  forall v, Acc (lchild (is_heap s)) v.
Proof.
  intros t env h es s Hi Hok R v. destruct (reachable_dev F c glob t env h es s Hi Hok R) as (I & A).
  exact (lchild_acc (is_heap s) (ai_fo _ _ A) (ai_acyc _ _ A) (wfh_fresh _ _ _ _ (inv_wfh _ _ _ _ I)) v).
Qed.

End Statements.
