(** * ILMachine.v — the IL machine over the PCUIC-shaped IL (DESIGN.md §4)

    M1 (DESIGN.md §10), ported from [model/theories/ILMachine.v] (the ZAM
    over structured code: [OPeval t] expands by [expand], the environment
    is a de Bruijn list, the heap abstract ([ILHeap], C38), the lazy extension with
    the two-frame update and the read-through).  What changes, and why:

    - **Readings** (§4.1): [lam_nest] ([IL.v]) gives a closure's arity and
      body, [spine] an application's head and arguments; a constructor
      spine with exactly [mr_npars r + mr_arity r] arguments is a block
      whose parameters are *ghost code* (never run by the machine), any
      other constructor spine is an [Actor] accumulator (C25: the ι/proj/fix
      sites accept both, so the arity reading needs no coherence premise in
      the lazy product).  [mreadings] adds the two machine readings to the
      calculus's [readings].
    - **Objects** (§4.2, C1, E4): [Oclos t rho] holds the λ-nest [t] itself
      (arity [lam_nest]); [Othunk] keeps its payload code and environment
      after [UPDATE] (the value in its own field), so [ILDecode.dv_thunk]
      reads the object — no source table, no captures (E11: the captures
      are [fvs p], a reading); [Oblock r pars rho fs] with ghost parameters;
      [Oprod] (C1: codomain closure allocated first); no immediates (D3).
    - **Atoms** (§4.2, E4, E5): every blocked head is an accumulator:
      [Aid] (an atom not δ-unfolded), [Actor] (a constructor application
      that is not a block), [Aclos] (β off, E5c; or the unfolded fixpoint
      body with β off, E5b), [Alet] (ζ off), [Afix] (fix off, or a
      recursive argument that is not a constructor), [Aproj], [Aswitch],
      [Aapp] (a product applied).  No [Aidu]/[Aopaque]: an IL atom is
      already per (kn, u) (D2), its instance is the table's.
    - **Flags** (§4.2): [istep F] fires β/ζ/ι/fix/proj iff [F] allows it
      and PCUIC's side condition holds on the IL data (C25), else builds or
      extends an accumulator.  δ is the global table: [GETGLOBAL g] returns
      the slot, an unevaluated thunk of [g]'s body when [f_delta F g], an
      [Aid g] accumulator otherwise ([ILGlobals.link]).  R4 (C30): the
      global thunk carries its slot index and decodes to [Iatom g];
      [GETGLOBAL] is administrative, δ fires at the thunk's force.
    - **No [IWrong] on scoped input** (§4.2, C25): every inspection site
      has an accumulator fallback; the only [None]s left are scoping and
      frame-discipline violations and the read-through fuel
      ([ILProgress]).

    Imports [IL], [ILRed], [ILHeap] (and MetaRocq's [BasicAst] for [aname])
    only. *)

From Stdlib Require Import List Arith PArith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed.
From IL2 Require Import ILHeap.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 0. The heap: [ILHeap.Heap], used only through its laws

    The heap is the abstract [ILHeap.IL_HEAP] interface (C38): [ilheap]
    and [ih_empty]/[ih_get]/[ih_set]/[ih_alloc]/[ih_next] below are its
    operations at [ilobj], and the lemmas after them its laws, the only
    facts about the heap any proof uses ([dune build
    @il2/theories/heapseal] checks it). *)

(** ** 1. Values, atoms, objects (§4.2) *)

Definition iloc := positive.

Inductive ilvalue : Type :=
| Vblk   : iloc -> ilvalue
  (** a pointer to a heap object *)
| Vfixc  : iloc -> nat -> ilvalue
  (** component [i] of the fixpoint block at [l] (the VM's interior pointer) *)
| Vdummy : ilvalue.
  (** the initial accumulator and function registers (the VM's [Val_unit]
      in [eval_to_patch]'s fake closure): never dereferenced, never stored *)

Inductive ilatom : Type :=
| Aid     : gidx -> ilatom
  (** an atom (a [tVar]/[tSort]/[tConst]/[tInd] at an instance) not
      δ-unfolded at [F] *)
| Actor   : gidx -> ilatom
  (** a constructor applied to a number of arguments other than its block
      reading (under- or over-applied): the arguments are the
      accumulator's *)
| Aclos   : ilvalue -> ilatom
  (** a λ-closure applied with β off (E5c); or, E5b, the unfolded body of
      a fixpoint component (an [Oclos]) with β off and fix on *)
| Alet    : aname -> il -> il -> il -> list ilvalue -> ilatom
  (** [Ilet na d A b] in an environment, ζ off *)
| Afix    : ilvalue -> ilvalue -> ilatom
  (** [ATOM_FIX (rec arg, the fixpoint applied to the arguments below it)]:
      fix off, or a recursive argument that is not a constructor *)
| Aproj   : gidx -> ilvalue -> ilatom
  (** a projection that does not fire (flag off or side condition) *)
| Aswitch : cinfo -> list il -> il -> ilvalue -> list (list (aname * option il) * il) -> list ilvalue -> ilatom
  (** a match that does not fire: parameters, predicate, scrutinee value,
      branches, and the environment they are in *)
| Aapp    : ilvalue -> ilatom.
  (** a product applied (E4; ill-typed, returned as it is) *)

Inductive ilobj : Type :=
| Oclos  : il -> list ilvalue -> ilobj
  (** the λ-nest (annotations inside) and its environment; arity
      [lam_nest]'s *)
| Opap   : ilvalue -> list ilvalue -> bool -> ilobj
  (** partial application (β on only, E5c): function, arguments in stack
      order, and whether re-entry skips the [GRABREC] test *)
| Ofix   : list (aname * il * nat * il) -> list ilvalue -> ilobj
  (** the mutual block: components (names and types ghost), environment *)
| Othunk : option gidx -> option ilvalue -> il -> list ilvalue -> ilobj
  (** R4 (C30): the global slot index for a thunk [ILGlobals.link]
      allocates ([None] for every thunk the machine allocates; the machine
      never reads it); the value once evaluated; the payload code and its
      environment, kept after [UPDATE] (§4.3: [dv_thunk] reads them) *)
| Oblock : gidx -> list il -> list ilvalue -> list ilvalue -> ilobj
  (** a saturated constructor: its table entry, the ghost parameters
      (code) and their environment, the fields *)
| Oprod  : aname -> ilvalue -> ilvalue -> ilobj
  (** C1: the domain value and the codomain λ-closure *)
| Oaccu  : ilatom -> list ilvalue -> ilobj.

Definition ilheap : Type := Heap.heap ilobj.

Definition ih_empty : ilheap := Heap.empty.
Definition ih_get (h : ilheap) (l : iloc) : option ilobj := Heap.get h l.
Definition ih_alloc (h : ilheap) (o : ilobj) : iloc * ilheap := Heap.alloc h o.
Definition ih_set (h : ilheap) (l : iloc) (o : ilobj) : ilheap := Heap.set h l o.
Definition ih_next (h : ilheap) : iloc := Heap.next h.

(** The laws ([ILHeap.IL_HEAP]'s, at [ilobj]). *)

Lemma ih_get_empty : forall l, ih_get ih_empty l = None.
Proof. intros. apply Heap.get_empty. Qed.
Lemma ih_next_empty : ih_next ih_empty = xH.
Proof. apply Heap.next_empty. Qed.
Lemma ih_get_set_eq : forall h l o, ih_get (ih_set h l o) l = Some o.
Proof. intros. apply Heap.get_set_eq. Qed.
Lemma ih_get_set_neq : forall h l l' o, l <> l' -> ih_get (ih_set h l o) l' = ih_get h l'.
Proof. intros. apply Heap.get_set_neq. assumption. Qed.
Lemma ih_next_set : forall h l o, ih_next (ih_set h l o) = ih_next h.
Proof. intros. apply Heap.next_set. Qed.
Lemma ih_alloc_loc : forall h o, fst (ih_alloc h o) = ih_next h.
Proof. intros. apply Heap.alloc_loc. Qed.
Lemma ih_next_alloc : forall h o, ih_next (snd (ih_alloc h o)) = Pos.succ (ih_next h).
Proof. intros. apply Heap.next_alloc. Qed.
Lemma ih_get_alloc_eq : forall h o, ih_get (snd (ih_alloc h o)) (ih_next h) = Some o.
Proof. intros. apply Heap.get_alloc_eq. Qed.
Lemma ih_get_alloc_neq : forall h o l, l <> ih_next h -> ih_get (snd (ih_alloc h o)) l = ih_get h l.
Proof. intros. apply Heap.get_alloc_neq. assumption. Qed.

(** Derived forms. *)

Lemma ih_get_set : forall h l o l', ih_get (ih_set h l o) l' = if Pos.eqb l l' then Some o else ih_get h l'.
Proof.
  intros h l o l'. destruct (Pos.eqb_spec l l') as [<-|Hne];
    [apply ih_get_set_eq|apply ih_get_set_neq; exact Hne].
Qed.

(** An allocation, destructured: the location is the frontier, the
    frontier moves by one, the object is there, nothing else changes. *)
Lemma ih_alloc_inv : forall h o l h', ih_alloc h o = (l, h') ->
  l = ih_next h /\ ih_next h' = Pos.succ l /\ ih_get h' l = Some o /\
  (forall l0, l0 <> l -> ih_get h' l0 = ih_get h l0).
Proof.
  intros h o l h' E.
  assert (El : l = ih_next h) by (rewrite <- (ih_alloc_loc h o), E; reflexivity).
  assert (Eh : h' = snd (ih_alloc h o)) by (rewrite E; reflexivity).
  subst l h'. split; [reflexivity|]. split; [apply ih_next_alloc|].
  split; [apply ih_get_alloc_eq|]. intros l0 Hne. apply ih_get_alloc_neq. exact Hne.
Qed.

(** Freshness of an allocation in a heap with nothing stored at or above
    its frontier (the machine's heaps: [ILAcycBase.hfresh]). *)
Lemma ih_alloc_new : forall h o, (forall l, (ih_next h <= l)%positive -> ih_get h l = None) ->
  ih_get h (fst (ih_alloc h o)) = None.
Proof. intros h o Hf. rewrite ih_alloc_loc. apply Hf, Pos.le_refl. Qed.

Fixpoint ih_allocs (h : ilheap) (os : list ilobj) : list ilvalue * ilheap :=
  match os with
  | [] => ([], h)
  | o :: os' => let (l, h1) := ih_alloc h o in let (vs, h2) := ih_allocs h1 os' in (Vblk l :: vs, h2)
  end.

Definition deref (h : ilheap) (v : ilvalue) : option ilobj :=
  match v with
  | Vblk l | Vfixc l _ => ih_get h l
  | Vdummy => None
  end.

Definition il_is_thunk (h : ilheap) (v : ilvalue) : bool :=
  match v with
  | Vblk l => match ih_get h l with Some (Othunk _ _ _ _) => true | _ => false end
  | _ => false
  end.

(** ** 2. Readings (§4.1)

    [lam_nest] and [spine] are [IL.v]'s; the machine adds the two table
    readings that decide a block: the number of parameters and the number
    of fields of a constructor entry (layer 2 reads the same numbers from
    [Compile]'s constructor table). *)

Record mreadings : Type := mkmreadings {
  mr_rd    : readings;
  mr_shape : gidx -> nat * nat
}.

(** WP-KP item 4: the two numbers of an entry are read together
    ([mr_shape]: one table read where the block row needed three; the
    kernel's [ci_cstr_nargs]); [mr_npars]/[mr_arity] are its components. *)
Notation mr_npars mr r := (fst (mr_shape mr r)).
Notation mr_arity mr r := (snd (mr_shape mr r)).

Definition nest_arity (t : il) : nat := let '(n, _, _) := lam_nest t in n.
Definition nest_body (t : il) : il := let '(_, _, b) := lam_nest t in b.
Definition is_lam (t : il) : bool := match t with Ilam _ _ _ => true | _ => false end.

(** ** 3. Code *)

Inductive iop : Type :=
| OPeval        : il -> iop                     (** the structured operation *)
| OPaccess      : nat -> iop                    (** [ACC]/[ENVACC] *)
| OPgetglobal   : gidx -> iop                   (** [GETGLOBAL]: an atom *)
| OPpusharg     : iop
| OPletbind     : aname -> il -> iop            (** [PUSH] for a [let] binder; name and type ghost *)
| OPunbind      : nat -> iop
| OPpushretaddr : list iop -> iop
| OPapply       : nat -> iop
| OPapplyn      : nat -> iop
| OPappterm     : nat -> iop
| OPreturn      : iop
| OPjump        : iop
| OPgrab        : il -> bool -> iop             (** [GRAB (nest_arity t)]; the λ-nest [t] ghost *)
| OPgrabrec     : nat -> il -> iop              (** [GRABREC rarg (nest_arity t)]; the body [t] ghost *)
| OPrestart     : iop
| OPclosure     : il -> iop                     (** [CLOSURE] of a λ-nest *)
| OPclosurerec  : list (aname * il * nat * il) -> nat -> iop
| OPctor        : gidx -> iop                   (** an unsaturated constructor head: [Actor r] *)
| OPmakeblock   : gidx -> list il -> nat -> iop (** entry, ghost parameters, number of fields *)
| OPmakeprod    : aname -> iop                  (** C1: domain in the accumulator, codomain on the stack *)
| OPbindfields  : cinfo -> list il -> list (aname * option il) -> iop
    (** a branch prologue: bind the fields, allocate the let thunks (E1, C9) *)
| OPproj        : gidx -> iop
| OPswitch      : cinfo -> list il -> il -> list (list (aname * option il) * il) -> list iop -> iop
| OPmakeswitch  : cinfo -> list il -> il -> list (list (aname * option il) * il) -> iop
| OPaccumulate  : iop
| OPlazy        : il -> iop
| OPforce       : iop
| OPupdate      : iop
| OPstop        : iop.

Definition icont := list iop.

(** ** 4. States *)

Inductive islot : Type :=
| Sarg   : ilvalue -> islot
| Sframe : icont -> ilvalue -> list ilvalue -> nat -> islot.

Record istate : Type := mkistate {
  is_code  : icont ;
  is_accu  : ilvalue ;
  is_fn    : ilvalue ;
  is_env   : list ilvalue ;
  is_stack : list islot ;
  is_ea    : nat ;
  is_heap  : ilheap
}.

(** The configuration: the readings and the global slots (one value per
    atom index: a thunk of the δ body or an [Aid] accumulator,
    [ILGlobals.link_heap]). *)
Record ilconfig : Type := mkilconfig {
  ic_mr      : mreadings ;
  ic_globals : list ilvalue
}.

Inductive ioutcome : Type :=
| IRunning : istate -> ioutcome
| IHalted  : ilvalue -> ilheap -> ioutcome
| IWrong   : nat -> istate -> ioutcome.

Definition IE_stuck  : nat := 2.
Definition IE_nocode : nat := 1.

(** ** 5. List helpers (total-or-[None]) *)

Fixpoint inth {A} (n : nat) (l : list A) : option A :=
  match n, l with
  | O, x :: _ => Some x
  | S n', _ :: tl => inth n' tl
  | _, nil => None
  end.

Fixpoint itake {A} (n : nat) (l : list A) : option (list A) :=
  match n with
  | O => Some nil
  | S n' => match l with
            | nil => None
            | x :: tl => match itake n' tl with Some r => Some (x :: r) | None => None end
            end
  end.

Fixpoint idrop {A} (n : nat) (l : list A) : option (list A) :=
  match n with
  | O => Some l
  | S n' => match l with nil => None | _ :: tl => idrop n' tl end
  end.

Fixpoint ireplace {A} (n : nat) (x : A) (l : list A) : option (list A) :=
  match n, l with
  | O, _ :: tl => Some (x :: tl)
  | S n', y :: tl => match ireplace n' x tl with Some r => Some (y :: r) | None => None end
  | _, nil => None
  end.

Fixpoint slot_vals (l : list islot) : option (list ilvalue) :=
  match l with
  | nil => Some nil
  | Sarg v :: tl => match slot_vals tl with Some r => Some (v :: r) | None => None end
  | Sframe _ _ _ _ :: _ => None
  end.

Definition stack_args (stk : list islot) (n : nat) : option (list ilvalue) :=
  match itake n stk with Some top => slot_vals top | None => None end.

Definition stack_val (stk : list islot) (n : nat) : option ilvalue :=
  match inth n stk with Some (Sarg v) => Some v | _ => None end.

(** ** 6. Constructor applications (C25)

    A block and an [Actor] accumulator are the same thing to every
    inspection site: a constructor entry and its arguments.  A block's
    ghost parameters become values only when a site needs one as a field
    (a table with a wrong [mr_npars]), as an unevaluated thunk of the code:
    zero cost when the readings agree with the [Icase]. *)

Definition ctor_view (h : ilheap) (v : ilvalue) : option (gidx * nat) :=
  match deref h v with
  | Some (Oblock r pars _ fs) => Some (r, length pars + length fs)
  | Some (Oaccu (Actor r) args) => Some (r, length args)
  | _ => None
  end.

Definition is_ctor (h : ilheap) (v : ilvalue) : bool :=
  match ctor_view h v with Some _ => true | None => false end.

(** The arguments from index [n] on (the fields of a branch). *)
Definition ctor_args_from (h : ilheap) (n : nat) (v : ilvalue) : option (list ilvalue * ilheap) :=
  match deref h v with
  | Some (Oblock _ pars prho fs) =>
      let (ths, h1) := ih_allocs h (map (fun p => Othunk None None p prho) (skipn n pars)) in
      Some (ths ++ skipn (n - length pars) fs, h1)
  | Some (Oaccu (Actor _) args) => Some (skipn n args, h)
  | _ => None
  end.

(** The argument at index [i] (a projection). *)
Definition ctor_arg (h : ilheap) (i : nat) (v : ilvalue) : option (ilvalue * ilheap) :=
  match deref h v with
  | Some (Oblock _ pars prho fs) =>
      match nth_error pars i with
      | Some p => let (l, h1) := ih_alloc h (Othunk None None p prho) in Some (Vblk l, h1)
      | None => match nth_error fs (i - length pars) with Some a => Some (a, h) | None => None end
      end
  | Some (Oaccu (Actor _) args) => match nth_error args i with Some a => Some (a, h) | None => None end
  | _ => None
  end.

(** A branch's context, bound as [ILRed.ictx_subst] substitutes it: an
    assumption takes the next field, a let binder an unevaluated thunk of
    its (Σ-relative) body over the outer values and the parameter thunks
    (E1; [get_branch]). *)
Fixpoint bind_ctx (h : ilheap) (parv : list ilvalue) (ctx : list (option il)) (rf : list ilvalue)
  : list ilvalue * ilheap :=
  match ctx with
  | [] => ([], h)
  | Some b :: ctx' =>
      let (s, h1) := bind_ctx h parv ctx' rf in
      let (l, h2) := ih_alloc h1 (Othunk None None b (s ++ List.rev parv)) in (Vblk l :: s, h2)
  | None :: ctx' =>
      match rf with
      | a :: rf' => let (s, h1) := bind_ctx h parv ctx' rf' in (a :: s, h1)
      | [] => ([], h)
      end
  end.

Definition has_let (ctx : list (aname * option il)) : bool :=
  existsb (fun d => match snd d with Some _ => true | None => false end) ctx.

(** ** 7. Entering a value *)

Definition fix_comps (l : iloc) (n : nat) : list ilvalue :=
  map (fun j => Vfixc l (n - 1 - j)) (seq 0 n).

Definition prologue (h : ilheap) (v : ilvalue) : option (icont * list ilvalue) :=
  match v with
  | Vblk l =>
      match ih_get h l with
      | Some (Oclos t rho) => Some (OPgrab t false :: OPeval (nest_body t) :: OPreturn :: nil, rho)
      | Some (Opap _ _ _) => Some (OPrestart :: nil, nil)
      | Some (Oaccu _ _) | Some (Oblock _ _ _ _) | Some (Oprod _ _ _) => Some (OPaccumulate :: nil, nil)
      | _ => None
      end
  | Vfixc l i =>
      match ih_get h l with
      | Some (Ofix mfix rho) =>
          match nth_error mfix i with
          | Some d =>
              Some (OPgrabrec (fd_rarg d) (fd_body d) :: OPgrab (fd_body d) true ::
                    OPeval (nest_body (fd_body d)) :: OPreturn :: nil,
                    fix_comps l (length mfix) ++ rho)
          | None => None
          end
      | _ => None
      end
  | Vdummy => None
  end.

Definition ienter (v : ilvalue) (stk : list islot) (ea : nat) (h : ilheap) : option ioutcome :=
  match prologue h v with
  | Some (code, rho) => Some (IRunning (mkistate code v v rho stk ea h))
  | None => None
  end.

(** ** 8. Forcing: read-through (bounded by the heap size) and the
    two-frame update *)

Fixpoint il_read_through (n : nat) (h : ilheap) (v : ilvalue) {struct n} : option ilvalue :=
  match n with
  | O => None
  | S n' =>
      match v with
      | Vblk l => match ih_get h l with
                  | Some (Othunk _ (Some w) _ _) => il_read_through n' h w
                  | _ => Some v
                  end
      | _ => Some v
      end
  end.

Definition il_rt_fuel (h : ilheap) : nat := S (Pos.to_nat (ih_next h)).

(** An unevaluated thunk runs its payload code in its environment over
    the update frame, which saves the thunk as its function register (for
    [OPupdate]); the function register itself is [Vdummy] while the payload
    runs (the code is a term, not a closure body: nothing reads it). *)
Definition il_force (s : istate) (v : ilvalue) (resume : icont) : option ioutcome :=
  let h := is_heap s in
  match il_read_through (il_rt_fuel h) h v with
  | None => None
  | Some w =>
      match deref h w with
      | Some (Othunk _ None p rho) =>
          Some (IRunning (mkistate (OPeval p :: OPreturn :: nil) w Vdummy rho
                            (Sframe (OPupdate :: nil) w nil 0 ::
                             Sframe resume (is_fn s) (is_env s) (is_ea s) :: is_stack s) 0 h))
      | Some (Othunk _ (Some _) _ _) => None   (* excluded: the read-through ends on a non-value *)
      | _ => Some (IRunning (mkistate resume w (is_fn s) (is_env s) (is_stack s) (is_ea s) h))
      end
  end.

(** ** 9. [expand]: the compilation equations over the readings *)

Fixpoint il_tailcall (k : icont) : bool :=
  match k with
  | OPreturn :: _ => true
  | OPunbind _ :: tl => il_tailcall tl
  | _ => false
  end.

(** Arguments right to left, each but the first followed by a push. *)
Fixpoint args_code (args : list il) (k : icont) : icont :=
  match args with
  | nil => k
  | a :: rest =>
      match rest with
      | nil => OPeval a :: k
      | _ => args_code rest (OPpusharg :: OPeval a :: k)
      end
  end.

Definition app_code (h : il) (args : list il) (k : icont) : icont :=
  let n := length args in
  if il_tailcall k then args_code args (OPpusharg :: OPeval h :: OPappterm n :: nil)
  else if Nat.leb n 4 then args_code args (OPpusharg :: OPeval h :: OPapplyn n :: k)
  else OPpushretaddr k :: args_code args (OPpusharg :: OPeval h :: OPapply n :: nil).

Definition block_code (r : gidx) (pars fields : list il) (k : icont) : icont :=
  match fields with
  | nil => OPmakeblock r pars 0 :: k
  | _ => args_code fields (OPmakeblock r pars (length fields) :: k)
  end.

Definition expand (mr : mreadings) (t : il) (k : icont) : icont :=
  match t with
  | Irel i => OPaccess i :: k
  | Iatom g => OPgetglobal g :: k
  | Iprod na A B => OPclosure (Ilam na A B) :: OPpusharg :: OPeval A :: OPmakeprod na :: k
  | Ilam _ _ _ => OPclosure t :: k
  | Ilet na d A b => OPeval d :: OPletbind na A :: OPeval b :: OPunbind 1 :: k
  | Iapp _ _ =>
      let '(h, args) := spine t in
      match h with
      | Ictor r =>
          if Nat.eqb (length args) (mr_npars mr r + mr_arity mr r)
          then block_code r (firstn (mr_npars mr r) args) (skipn (mr_npars mr r) args) k
          else app_code h args k
      | _ => app_code h args k
      end
  | Ictor r =>
      if Nat.eqb (mr_npars mr r + mr_arity mr r) 0 then OPmakeblock r [] 0 :: k else OPctor r :: k
  | Icase ci pars pr c brs =>
      if il_tailcall k then OPeval c :: OPswitch ci pars pr brs k :: nil
      else OPeval c :: OPpushretaddr k :: OPswitch ci pars pr brs (OPjump :: nil) :: nil
  | Iproj p c => OPeval c :: OPproj p :: k
  | Ifix mfix i => OPclosurerec mfix i :: k
  | Ithunk p => OPlazy p :: k
  | Iforce p => OPeval p :: OPforce :: k
  end.

(** ** 10. The step function [istep F] *)

Section Step.
Variable F : flags.
Variable c : ilconfig.

Local Definition mr : mreadings := ic_mr c.
Local Definition rd : readings := mr_rd (ic_mr c).

Definition istep_opt (s : istate) : option ioutcome :=
  let h := is_heap s in
  let stk := is_stack s in
  let ea := is_ea s in
  let accu := is_accu s in
  let rho := is_env s in
  let fn := is_fn s in
  match is_code s with
  | nil => None
  | op :: k =>
    let cont (code : icont) (a f : ilvalue) (e : list ilvalue) (st : list islot) (n : nat) (hh : ilheap) :=
      Some (IRunning (mkistate code a f e st n hh)) in
    let next (a : ilvalue) := cont k a fn rho stk ea h in
    (* allocate an object, put it in the accumulator *)
    let alloc_next (o : ilobj) := let (l, h') := ih_alloc h o in cont k (Vblk l) fn rho stk ea h' in
    (* allocate an accumulator of the function register and the [S ea]
       arguments, and return it (β off, E5c; ACCUMULATE) *)
    let accu_return (o : list ilvalue -> ilobj) (hh : ilheap) :=
      match stack_args stk (S ea), idrop (S ea) stk with
      | Some vs, Some rest =>
          let (l, h') := ih_alloc hh (o vs) in
          match rest with
          | Sframe code f e n :: tl => cont code (Vblk l) f e tl n h'
          | _ => None
          end
      | _, _ => None
      end in
    match op with
    (* ---- the structured operation; ζ off: an [Alet] accumulator ---- *)
    | OPeval t =>
        match t with
        | Ilet na d A b => if f_zeta F then cont (expand mr t k) accu fn rho stk ea h
                           else alloc_next (Oaccu (Alet na d A b rho) nil)
        | _ => cont (expand mr t k) accu fn rho stk ea h
        end

    (* ---- register moves ---- *)
    | OPaccess i => match inth i rho with Some v => next v | None => None end
    (* [gidx_to_nat] here is fine: this heap machine is proof-only (not extracted) and its list of
       globals is positional; the extracted machines key their tables by the [gidx] itself. *)
    | OPgetglobal g => match inth (gidx_to_nat g) (ic_globals c) with Some v => next v | None => None end
    | OPpusharg => cont k accu fn rho (Sarg accu :: stk) ea h
    | OPletbind _ _ => cont k accu fn (accu :: rho) stk ea h
    | OPunbind n => match idrop n rho with Some rho' => cont k accu fn rho' stk ea h | None => None end

    (* ---- calls and returns ---- *)
    | OPpushretaddr resume => cont k accu fn rho (Sframe resume fn rho ea :: stk) 0 h
    | OPapply n =>
        if il_is_thunk h accu then il_force s accu (op :: k) else ienter accu stk (n - 1) h
    | OPapplyn n =>
        if il_is_thunk h accu then il_force s accu (op :: k)
        else match itake n stk, idrop n stk with
             | Some args, Some rest => ienter accu (args ++ Sframe k fn rho ea :: rest) (n - 1) h
             | _, _ => None
             end
    | OPappterm n =>
        if il_is_thunk h accu then il_force s accu (op :: k) else ienter accu stk (ea + n - 1) h
    | OPreturn | OPjump =>
        if Nat.ltb 0 ea then
          if il_is_thunk h accu then il_force s accu (OPreturn :: nil) else ienter accu stk (ea - 1) h
        else match stk with
             | Sframe code f e n :: tl => cont code accu f e tl n h
             | _ => None
             end
    | OPrestart =>
        match deref h fn with
        | Some (Opap f args skip) =>
            match prologue h f with
            | Some (code, rho') =>
                let code' := if skip then match code with _ :: tl => tl | nil => nil end else code in
                cont code' accu f rho' (map Sarg args ++ stk) (ea + length args) h
            | None => None
            end
        | _ => None
        end
    | OPgrab t skip =>
        let ar := nest_arity t in
        if Nat.eqb ar 0 || f_beta F then
          if Nat.leb ar (S ea) then
            (* β (ar times): the arguments into the environment *)
            match stack_args stk ar, idrop ar stk with
            | Some args, Some rest => cont k accu fn (List.rev args ++ rho) rest (ea + 1 - ar) h
            | _, _ => None
            end
          else
            (* too few: a partial application, returned *)
            accu_return (fun vs => Opap fn vs skip) h
        else
          (* β off (E5c): an [Aclos] accumulator whatever the count *)
          accu_return (Oaccu (Aclos fn)) h
    | OPgrabrec r t =>
        let body (s' : istate) : option ioutcome :=
          let h := is_heap s' in
          let stk := is_stack s' in
          let ea := is_ea s' in
          let unfold_it :=
            f_fix F && Nat.leb r ea &&
            match stack_val stk r with Some v => is_ctor h v | None => false end in
          if unfold_it then
            if f_beta F || Nat.eqb (nest_arity t) 0 then
              (* (1) fix: fall through to the [GRAB] *)
              Some (IRunning (mkistate k (is_accu s') (is_fn s') (is_env s') stk ea h))
            else
              (* (1') E5b: fix on, β off: the unfolded body as a closure,
                 in an [Aclos] accumulator with all the arguments *)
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
            (* (2) too few arguments: a partial application at the outer restart *)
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
            (* (3) fix off, or the recursive argument is not a constructor:
               [Afix (rec arg, fix applied to the r arguments below)] *)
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
            end in
        (* the recursive argument is forced first (with fix on only) *)
        if f_fix F && Nat.leb r ea then
          match stack_val stk r with
          | Some v0 =>
              if il_is_thunk h v0 then
                match il_read_through (il_rt_fuel h) h v0 with
                | Some w =>
                    match ireplace r (Sarg w) stk with
                    | Some stk' =>
                        let s' := mkistate (op :: k) accu fn rho stk' ea h in
                        if il_is_thunk h w then il_force s' w (op :: k) else body s'
                    | None => None
                    end
                | None => None
                end
              else body s
          | None => None
          end
        else body s

    (* ---- closures ---- *)
    | OPclosure t => alloc_next (Oclos t rho)
    | OPclosurerec mfix i => let (l, h') := ih_alloc h (Ofix mfix rho) in cont k (Vfixc l i) fn rho stk ea h'

    (* ---- constructors, products ---- *)
    | OPctor r => alloc_next (Oaccu (Actor r) nil)
    | OPmakeblock r pars sz =>
        if Nat.eqb sz 0 then alloc_next (Oblock r pars rho nil)
        else match stack_args stk (sz - 1), idrop (sz - 1) stk with
             | Some vs, Some stk' => let (l, h') := ih_alloc h (Oblock r pars rho (accu :: vs)) in
                                     cont k (Vblk l) fn rho stk' ea h'
             | _, _ => None
             end
    | OPmakeprod na =>
        match stk with
        | Sarg vB :: stk' => let (l, h') := ih_alloc h (Oprod na accu vB) in cont k (Vblk l) fn rho stk' ea h'
        | _ => None
        end

    (* ---- ι: the branch prologue ---- *)
    | OPbindfields ci pars ctx =>
        match ctor_args_from h (ci_npar_i ci) accu with
        | Some (fields, h1) =>
            let (parv, h2) := if has_let ctx then ih_allocs h1 (map (fun p => Othunk None None p rho) pars)
                              else (nil, h1) in
            let (sv, h3) := bind_ctx h2 parv (map snd ctx) (List.rev fields) in
            cont k accu fn (sv ++ rho) stk ea h3
        | None => None
        end

    (* ---- proj ---- *)
    | OPproj p =>
        if il_is_thunk h accu then il_force s accu (op :: k) else
        let fired :=
          if f_proj F p then
            match ctor_view h accu with
            | Some (r, n) =>
                if gidx_eqb (cr_ind rd r) (pr_ind rd p) && Nat.eqb (cr_c rd r) 0
                then ctor_arg h (pr_npars rd p + pr_arg rd p) accu else None
            | None => None
            end
          else None in
        match fired with
        | Some (v, h') => cont k v fn rho stk ea h'
        | None => alloc_next (Oaccu (Aproj p accu) nil)
        end

    (* ---- ι: the switch ---- *)
    | OPswitch ci pars pr brs bk =>
        if il_is_thunk h accu then il_force s accu (op :: k) else
        let stuck := cont (OPmakeswitch ci pars pr brs :: bk) accu fn rho stk ea h in
        if f_iota F then
          match ctor_view h accu with
          | Some (r, n) =>
              if gidx_eqb (cr_ind rd r) (ci_ind_i ci) then
                match nth_error brs (cr_c rd r) with
                | Some (ctx, b) =>
                    if Nat.eqb n (ci_npar_i ci + iassum ctx)
                    then cont (OPbindfields ci pars ctx :: OPeval b :: OPunbind (length ctx) :: bk)
                              accu fn rho stk ea h
                    else stuck
                | None => stuck
                end
              else stuck
          | None => stuck
          end
        else stuck
    | OPmakeswitch ci pars pr brs => alloc_next (Oaccu (Aswitch ci pars pr accu brs rho) nil)
    | OPaccumulate =>
        match deref h fn with
        | Some (Oaccu a old) => accu_return (fun vs => Oaccu a (old ++ vs)) h
        | Some (Oblock r pars prho fs) =>
            (* a block applied: an [Actor] of all its arguments (ill-typed) *)
            let (ths, h1) := ih_allocs h (map (fun p => Othunk None None p prho) pars) in
            accu_return (fun vs => Oaccu (Actor r) (ths ++ fs ++ vs)) h1
        | Some (Oprod _ _ _) => accu_return (Oaccu (Aapp fn)) h
        | _ => None
        end

    (* ---- the lazy extension ---- *)
    | OPlazy p => alloc_next (Othunk None None p rho)
    | OPforce => if il_is_thunk h accu then il_force s accu k else next accu
    | OPupdate =>
        match fn with
        | Vblk l =>
            match ih_get h l with
            | Some (Othunk tg _ p e0) =>
                let h' := ih_set h l (Othunk tg (Some accu) p e0) in
                match stk with
                | Sframe code f e n :: tl => cont code accu f e tl n h'
                | _ => None
                end
            | _ => None
            end
        | _ => None
        end
    | OPstop => Some (IHalted accu h)
    end
  end.

Definition istep (s : istate) : ioutcome :=
  match istep_opt s with
  | Some o => o
  | None => match is_code s with nil => IWrong IE_nocode s | _ => IWrong IE_stuck s end
  end.

Fixpoint irunp (fuel : positive) (s : istate) {struct fuel} : ioutcome :=
  match fuel with
  | xH => istep s
  | xO f => match irunp f s with IRunning s' => irunp f s' | o => o end
  | xI f => match istep s with
            | IRunning s1 => match irunp f s1 with IRunning s2 => irunp f s2 | o => o end
            | o => o
            end
  end.

End Step.

Inductive ilresult : Type :=
| IStopped   : ilvalue -> ilheap -> ilresult
| IStuck     : nat -> istate -> ilresult
| IOutOfFuel : istate -> ilresult.

Definition il_run (F : flags) (c : ilconfig) (fuel : positive) (s : istate) : ilresult :=
  match irunp F c fuel s with
  | IHalted v h => IStopped v h
  | IWrong e s' => IStuck e s'
  | IRunning s' => IOutOfFuel s'
  end.

(** The initial state: the program with the free variables' values as the
    environment ([eval_to_patch]'s fake closure read as a list). *)
Definition il_init (t : il) (env : list ilvalue) (h : ilheap) : istate :=
  mkistate (OPeval t :: OPstop :: nil) Vdummy Vdummy env nil 0 h.
