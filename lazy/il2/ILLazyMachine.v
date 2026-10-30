(** * ILLazyMachine.v — the lazy product's evaluator on trees (M2b, DESIGN.md §19 C41)

    R7b: definitions only (no proofs at this gate).  The same IL, tables,
    readings and flags as the heap machine ([ILMachine.istep F]); the
    same rows, read as a big-step evaluator:

    - **Values are trees** ([tvalue]): the heap machine's objects
      ([ILMachine.ilobj]) with the pointers replaced by the objects
      themselves.  [Vblk l] becomes the object, [Vfixc l i] the fixpoint
      block with its component index, [deref] the identity; no heap, no
      locations, no update frames, no read-through.
    - **Thunks** ([Tthunk]) keep their payload code and environment as
      ghost data (as [Othunk] does, §4.2; a field erased by extraction,
      see §1) and their value as a sealed
      suspension ([Thunk.thunk], call by name in Rocq, [Lazy.t] once
      extracted: call by need).  Forcing is nested: the suspension runs
      the payload to a non-thunk value ([force_val] needs no loop).
    - **The rows** (§4.2's table, [ILMachine.istep_opt]): [eval] is
      [OPeval t] with the argument stack [args] (first argument first)
      and [apply] is [APPLY]/[RESTART]/[GRAB]/[GRABREC]/[ACCUMULATE] on
      the value; each fired or blocked case builds what the
      corresponding row builds (closures, paps with their skip bit,
      [Aclos]/[Afix]/[Actor]/[Aswitch]/[Aproj]/[Alet]/[Aapp]
      accumulators, blocks with ghost parameters, let thunks of a branch
      prologue, parameter thunks).  Forcing happens at the inspection
      sites only (application of a thunk, the scrutinee of a match or a
      projection, [Iforce], the recursive argument of a fixpoint with fix
      on and a relevant recursive argument, [ILRed.fd_rel_ok]), exactly
      where the heap machine calls [il_force] (which, until Phase V of
      the lazy port adapts it, has no relevance test).
    - **Fuel is depth fuel**: every nested call consumes one unit; a
      suspension captures the fuel of its creation.  Tail calls
      ([eval] → [apply] → [eval] on a body) are OCaml tail calls once
      extracted, so fuel bounds the length of a chain of nested calls
      and of a tail-call loop, not the total work of the run.
    - **Globals** (C30, C35): one slot per atom [g < ng], built in
      dependency order: a δ-atom's slot is a thunk (tagged [Some g]) of
      its code whose table is the *prefix* [< g] ([lazy_front] checks
      [glob_below_b]: a δ body mentions only older atoms), so no cyclic
      value is built; the other atoms are [Aid g] accumulators.  The
      table is a persistent binary trie on [positive] (O(log ng)
      lookups).
    - **Kernel steps** (ARCH-A, [lazy/gates/ARCH-PLAN.md] §1,
      [LAZY_URP_NOFUEL.md] §2.18; packet M merged the former [ILKMachine]
      copy into this file, one machine): the two kernel transitions the
      rows above did not take, Rocq's case inversion ([cClosure.knr]'s
      [FCaseInvert], [case_inversion]) and Lean's quotient step
      ([whnf_core]'s [quot_reduce_rec]), in ONE pass, as the kernels take
      them.
      - **Readings** ([grules], the kernel's [info_env]): per inductive table
        index its singleton shape ([gr_sing]: an irrelevant inductive with one
        field-less constructor, [Inductive.should_invert_case]; [ss_nidx] its
        number of indices), per atom its quotient role ([gr_quot]).  il2 stays
        generic over globals: the front builds [grules] as it builds
        [readings] (ARCH-B); [gr_none] reads nothing: neither T1 nor T2 fires.
      - **Hooks** ([hooks]): the two calls the kernels make OUTWARD from their
        machine, with their own fuel: [hk_guard] (Rocq's [!conv] in
        [case_inversion], the motive at the constructor's indices against the
        motive at the stored ones; here on the stuck switch's data) and
        [hk_whnf] (Lean's full [whnf] on the matched node).  [None] is "no
        answer" (fuel): the run has no value ([Tbot]), as on fuel.
      - **T1** ([eval]'s [Icase] row, ι not firing on the forced scrutinee):
        ι on ([f_iota], the kernel's [fMATCH]), the case Relevant, the
        inductive a singleton shape, the unique branch binding nothing
        ([sing_fires]): with no index the branch is taken WITHOUT any hook
        ([Array.is_empty indices]); with indices [hk_guard] decides
        ([Some true]: the branch; [Some false]: the stuck switch, the kernel's
        [knr_ret]).  The branch runs under the SAME stack ([knit … c stk]).
      - **T2** ([apply]'s accumulator row): an accumulator [TAid g] with
        [gr_quot g] an eliminator ([QRlift]: matched position 5, [QRind]: 4)
        and more than the matched position's arguments: the node is reduced by
        [hk_whnf]; a [Quot.mk] spine with exactly three arguments gives
        [args[3]] applied to the spine's third argument and the arguments
        after the node (Lean's [quot_reduce_rec] verbatim); otherwise the
        accumulator as it is (the node NOT replaced by its weak head: no
        re-plug, as Lean).  The row is [apply]'s (not only [Iatom]'s): an
        eliminator accumulating its arguments in several applications fires
        when the last one arrives, as Lean's [whnf_core] on the whole spine.
      - Deviation from the probe ([lazy/gates/arch/arch_probe.v] P1):
        [gr_quot] reads il2's own [qrole] (not [Environment.quot_kind]): il2
        imports [BasicAst] only; the front maps [QuotMk]/[QuotLift]/[QuotInd]
        to [QRmk]/[QRlift]/[QRind] ([QuotType] reads nothing).
      - δ is untouched ([f_delta] on the table's slots), T3 (cofixpoints)
        is not here (IL has no cofixpoint; the value engines decline them, W-PLAN §14). *)

From Stdlib Require Import List Arith PArith.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel.
Import ListNotations.

Open Scope bool_scope.

(** ** 1. Values *)

(** Ghost data (R7c, trigger R7c-1): the thunk's global tag, payload
    code and environment are an ordinary [Type] field that no function of
    the evaluator or the readback reads, erased from the extracted code
    by [Extraction Implicit Tthunk [1]] ([il2/extract/Extract.v]; the
    extractor's [SafeImplicits] check refuses any computational use of
    the field, and thunkseal checks the directive).  R7b's [Prop] box
    ([ghost]) is gone: under proof irrelevance (consistent with Rocq) all
    its inhabitants are equal, so a decoding that opened it could not
    tell a global thunk from a local one or one payload from another,
    and no statement universal in the decoding of an input was provable
    ([ILLazySoundCex.v]).  Measured at R7b: keeping the payload's
    environment alive at run time (a field present in the extracted
    value) doubles fold200 (1.2 s against 0.63 s); erased, nothing is
    kept. *)
Inductive tvalue : Type :=
| Tclos  : il -> list tvalue -> tvalue
  (** [Oclos]: the λ-nest and its environment *)
| Tpap   : tvalue -> list tvalue -> bool -> tvalue
  (** [Opap]: function, arguments (first first), the skip bit *)
| Tfix   : list (aname * il * nat * il) -> list tvalue -> nat -> tvalue
  (** [Ofix] + the component index ([Vfixc]) *)
| Tthunk : option gidx * il * list tvalue -> Thunk.thunk tvalue -> tvalue
  (** [Othunk]: the global slot (if a linker thunk), the payload code and
      its environment as *ghost* data (the decoding reads it, the
      evaluator does not, extraction erases it), and the suspension of
      the payload's value *)
| Tblock : gidx -> nat -> il -> list tvalue -> list tvalue -> tvalue
  (** [Oblock]: entry, number of parameters [np], the constructor spine
      whose first [np] arguments are the ghost parameters ([tblock_pars]:
      read from the code, nothing allocated), their environment ([nil]
      when [np = 0]), the fields *)
| Tprod  : aname -> tvalue -> tvalue -> tvalue
  (** [Oprod]: domain value, codomain λ-closure *)
| Taccu  : tatom -> list tvalue -> tvalue
  (** [Oaccu] *)
| Tbot   : tvalue
  (** no value: the depth fuel ran out, or an ill-scoped index (the heap
      machine's [None]/[IWrong]); an immediate once extracted, so that a
      run returns its value unboxed and a forced suspension forwards to
      the value itself (no [Some] box retained per thunk) *)
with tatom : Type :=
| TAid     : gidx -> tatom
| TActor   : gidx -> tatom
| TAclos   : tvalue -> tatom
| TAlet    : aname -> il -> il -> il -> list tvalue -> tatom
| TAfix    : tvalue -> tvalue -> tatom
| TAproj   : gidx -> tvalue -> tatom
| TAswitch : cinfo -> list il -> il -> tvalue -> list (list (aname * option il) * il) -> list tvalue -> tatom
| TAapp    : tvalue -> tatom.

(** A forced value is never a thunk: the suspension runs to [force_val]. *)
Definition force_val (v : tvalue) : tvalue :=
  match v with
  | Tthunk _ th => Thunk.force th
  | _ => v
  end.

(** [ILMachine.ctor_view] without the pair: is it a constructor
    application, its entry, its number of arguments. *)
Definition tis_ctor (v : tvalue) : bool :=
  match v with Tblock _ _ _ _ _ | Taccu (TActor _) _ => true | _ => false end.
Definition tctor_r (v : tvalue) : gidx :=
  match v with Tblock r _ _ _ _ | Taccu (TActor r) _ => r | _ => gidx_first end.
Definition tctor_n (v : tvalue) : nat :=
  match v with Tblock _ np _ _ fs => np + length fs | Taccu (TActor _) args => length args | _ => 0 end.

(** WP-GIDX step 6: the arity tests of the machine rows without building
    the numbers they compare ([np + length fs], [a + b] in unary are
    allocations): [len_sum_is l a b] is [length l =? a + b],
    [ctor_n_is v a b] is [tctor_n v =? a + b] ([ctor_n_is_spec]). *)
Fixpoint len_is {A} (l : list A) (n : nat) : bool :=
  match l, n with [], O => true | _ :: l', S n' => len_is l' n' | _, _ => false end.

Fixpoint len_sum_is {A} (l : list A) (a b : nat) {struct a} : bool :=
  match a with
  | O => len_is l b
  | S a' => match l with _ :: l' => len_sum_is l' a' b | [] => false end
  end.

Fixpoint sum_len_is {A} (np : nat) (fs : list A) (a b : nat) {struct np} : bool :=
  match np with
  | O => len_sum_is fs a b
  | S np' =>
      match a with
      | S a' => sum_len_is np' fs a' b
      | O => match b with S b' => sum_len_is np' fs O b' | O => false end
      end
  end.

Definition ctor_n_is (v : tvalue) (a b : nat) : bool :=
  match v with
  | Tblock _ np _ _ fs => sum_len_is np fs a b
  | Taccu (TActor _) args => len_sum_is args a b
  | _ => match a, b with O, O => true | _, _ => false end
  end.

Lemma len_is_spec {A} : forall (l : list A) n, len_is l n = Nat.eqb (length l) n.
Proof. induction l as [|x l IH]; intros [|n]; cbn; try reflexivity. apply IH. Qed.

Lemma len_sum_is_spec {A} : forall a (l : list A) b, len_sum_is l a b = Nat.eqb (length l) (a + b).
Proof.
  induction a as [|a IH]; intros l b; [exact (len_is_spec l b)|]. cbn [len_sum_is].
  destruct l as [|x l]; cbn; [reflexivity|]. apply IH.
Qed.

Lemma sum_len_is_spec {A} : forall np (fs : list A) a b, sum_len_is np fs a b = Nat.eqb (np + length fs) (a + b).
Proof.
  induction np as [|np IH]; intros fs a b; [exact (len_sum_is_spec a fs b)|]. cbn [sum_len_is].
  destruct a as [|a]; cbn; [|apply IH]. destruct b as [|b]; cbn; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma ctor_n_is_spec v a b : ctor_n_is v a b = Nat.eqb (tctor_n v) (a + b).
Proof.
  destruct v as [| | | |r np bt prho fs| |x args|]; cbn [ctor_n_is tctor_n];
    try (destruct a, b; reflexivity).
  - apply sum_len_is_spec.
  - destruct x; try (destruct a, b; reflexivity). apply len_sum_is_spec.
Qed.

Definition tctor_view (v : tvalue) : option (gidx * nat) :=
  if tis_ctor v then Some (tctor_r v, tctor_n v) else None.

(** [ILMachine.fix_comps]: the components, last first ([tfix_comps_from]
    counts down without building [seq]). *)
Fixpoint tfix_comps_from (mfix : list (aname * il * nat * il)) (rho : list tvalue) (k : nat) : list tvalue :=
  match k with O => nil | S k' => Tfix mfix rho k' :: tfix_comps_from mfix rho k' end.

(** [tfix_comps mfix rho ++ rho] in one pass. *)
Fixpoint tfix_env_from (mfix : list (aname * il * nat * il)) (rho : list tvalue) (k : nat) : list tvalue :=
  match k with O => rho | S k' => Tfix mfix rho k' :: tfix_env_from mfix rho k' end.

Definition tfix_comps (mfix : list (aname * il * nat * il)) (rho : list tvalue) : list tvalue :=
  tfix_comps_from mfix rho (length mfix).

(** [nest_arity]/[nest_body] without building [lam_nest]'s domain list. *)
Fixpoint tnest_arity (t : il) : nat := match t with Ilam _ _ b => S (tnest_arity b) | _ => O end.
Fixpoint tnest_body (t : il) : il := match t with Ilam _ _ b => tnest_body b | _ => t end.

(** The head of an application spine ([fst (spine t)], no list built). *)
Fixpoint app_head (t : il) : il := match t with Iapp f _ => app_head f | _ => t end.

(** A block's ghost parameters: the first [np] arguments of its spine.
    WP-KP item 3a: no spine walk when there are none ([np = 0], every
    constructor of a parameterless inductive: the kernel's [FConstruct]
    carries its arguments as an array and walks nothing); [tblock_pars_eq]
    is the old definition. *)
Definition tblock_pars (np : nat) (t : il) : list il :=
  match np with O => nil | _ => firstn np (snd (spine t)) end.

Lemma tblock_pars_eq np t : tblock_pars np t = firstn np (snd (spine t)).
Proof. destruct np; reflexivity. Qed.

(** The number of arguments of a spine ([length (snd (spine t))], no list
    built). *)
Fixpoint spine_len (t : il) : nat := match t with Iapp f _ => S (spine_len f) | _ => O end.

(** WP-GIDX step 6: [spine_len t =? np + ar] walking the spine against
    [ar], then [np] ([spine_len_is_spec]); no number is built. *)
Fixpoint spine_len_is (t : il) (np ar : nat) : bool :=
  match t with
  | Iapp f _ =>
      match ar with
      | S ar' => spine_len_is f np ar'
      | O => match np with S np' => spine_len_is f np' O | O => false end
      end
  | _ => match np, ar with O, O => true | _, _ => false end
  end.

Lemma spine_len_is_spec t np ar : spine_len_is t np ar = Nat.eqb (spine_len t) (np + ar).
Proof.
  revert np ar. induction t; intros np ar; cbn [spine_len_is spine_len];
    try (destruct np, ar; reflexivity).
  destruct ar as [|ar].
  - destruct np as [|np]; [reflexivity|]. rewrite IHt1. cbn. rewrite !Nat.add_0_r. reflexivity.
  - rewrite IHt1. cbn. rewrite Nat.add_succ_r. reflexivity.
Qed.

(** [List.rev_append (firstn k l) acc] in one pass (the environment
    [GRAB] builds). *)
Fixpoint rev_firstn {A} (k : nat) (l acc : list A) : list A :=
  match k, l with
  | S k', x :: l' => rev_firstn k' l' (x :: acc)
  | _, _ => acc
  end.

(** [Nat.leb k (length l)], walking at most [k] cells. *)
Fixpoint enough {A} (k : nat) (l : list A) : bool :=
  match k, l with
  | O, _ => true
  | S _, nil => false
  | S k', _ :: l' => enough k' l'
  end.

Fixpoint treplace {A} (n : nat) (x : A) (l : list A) : list A :=
  match n, l with
  | O, _ :: tl => x :: tl
  | S n', y :: tl => y :: treplace n' x tl
  | _, nil => nil
  end.

(** ** 2. The global table: a persistent trie on [positive] *)

Inductive ptrie (A : Type) : Type :=
| PLeaf : ptrie A
| PNode : ptrie A -> option A -> ptrie A -> ptrie A.
Arguments PLeaf {A}. Arguments PNode {A}.

Fixpoint pt_get {A} (t : ptrie A) (p : positive) {struct p} : option A :=
  match t with
  | PLeaf => None
  | PNode l o r => match p with xH => o | xO q => pt_get l q | xI q => pt_get r q end
  end.

Fixpoint pt_set {A} (t : ptrie A) (p : positive) (a : A) {struct p} : ptrie A :=
  match t with
  | PLeaf =>
      match p with
      | xH => PNode PLeaf (Some a) PLeaf
      | xO q => PNode (pt_set PLeaf q a) None PLeaf
      | xI q => PNode PLeaf None (pt_set PLeaf q a)
      end
  | PNode l o r =>
      match p with
      | xH => PNode l (Some a) r
      | xO q => PNode (pt_set l q a) o r
      | xI q => PNode l o (pt_set r q a)
      end
  end.

Definition gtab : Type := ptrie tvalue.
(** WP-V7 step 7: the slots are keyed by their [gidx] itself (binary). *)
Definition gget (G : gtab) (g : gidx) : option tvalue := pt_get G g.
Definition gset (G : gtab) (g : gidx) (v : tvalue) : gtab := pt_set G g v.

(** ** 3. Tests and readings that extract without fan-out (R7b C47)

    A [match] with a catch-all branch is compiled by Rocq into one branch
    per constructor, each re-building the scrutinee; the evaluator tests
    with these functions instead ([is_bot], [ctor_head]). *)

Definition is_bot (v : tvalue) : bool := match v with Tbot => true | _ => false end.

(** The constructor at the head of an application spine, if any. *)
Definition ctor_head (t : il) : option gidx := match app_head t with Ictor r => Some r | _ => None end.

(** C45: a suspension that forces to no value (fuel ran out while the
    environment was being built): it keeps its code and environment as
    ghost data, like every thunk, so that every environment the evaluator
    builds has the length its code expects. *)
Definition botthunk (p : il) (e : list tvalue) : tvalue := Tthunk (None, p, e) (Thunk.pure Tbot).

Fixpoint botthunks (ps : list il) (e : list tvalue) : list tvalue :=
  match ps with nil => nil | p :: ps' => botthunk p e :: botthunks ps' e end.

(** A branch context bound at fuel [0]: the fields for the assumptions,
    bot-thunks for the let binders ([ILMachine.bind_ctx]'s shape). *)
Fixpoint bind_ctx_bot (parv : list tvalue) (cx : list (aname * option il)) (rf : list tvalue) : list tvalue :=
  match cx with
  | nil => nil
  | (_, Some bd) :: cx' => let s := bind_ctx_bot parv cx' rf in botthunk bd (s ++ List.rev parv) :: s
  | (_, None) :: cx' => match rf with a :: rf' => a :: bind_ctx_bot parv cx' rf' | nil => nil end
  end.

(** Are the first [np] arguments of the spine [t] (a block's ghost
    parameters) closed, skipping its last [skip] arguments (the fields)? *)
Fixpoint tpars_closed (t : il) (skip : nat) : bool :=
  match t with
  | Iapp f a => match skip with S k => tpars_closed f k | O => iclosed 0 a && tpars_closed f 0 end
  | _ => true
  end.

(** A block's parameter environment (C47): none if its parameters are
    closed (monomorphic code: [nat], [bool], ...), else the allocation
    environment.  Measured at R7c: trimming the environment below the
    parameters' smallest free index (a filler in the positions no
    parameter reads) promoted more, not less (rev1000: 28.7 against
    21.5 MB), and was slower. *)
Definition tblock_env (t : il) (arity : nat) (env : list tvalue) : list tvalue :=
  if tpars_closed t arity then nil else env.

(** WP-U7f2b ([LAZY_URP_NOFUEL.md] §2.5): the let binders of a branch
    context the branch body can reach.  Position [0] of [cx] is the
    innermost binder (de Bruijn [0] of the body); [F] are the free indices
    still to be served; a reached let binder adds the free indices of its
    own body, which runs below the binders after it (index [i] of the
    body at position [j] is position [j + 1 + i]).  [bind_ctx] suspends
    only the reached let bodies; an unreached one gets il2's bottom
    suspension [botthunk] (same ghost, never forced: nothing can read
    its position).  Deviation from il2 (which suspends every let body):
    the fuel-free evaluator's domain is strong (every issued deferred
    call must terminate), so a suspension nothing can force is not
    issued. *)
Fixpoint used_mask (cx : list (aname * option il)) (F : list nat) : list bool :=
  match cx with
  | [] => []
  | (_, ob) :: cx' =>
      let u := existsb (Nat.eqb 0) F in
      let F' := map pred (filter (fun i => negb (Nat.eqb i 0)) F) in
      u :: used_mask cx' (match ob with Some bd => if u then fvs 0 bd ++ F' else F' | None => F' end)
  end.

(** ** 1. Readings and hooks *)

(** An irrelevant inductive with one field-less constructor: its number of
    parameters and of indices. *)
Record sing_shape : Type := mksing { ss_npars : nat; ss_nidx : nat }.

(** The quotient roles of an atom ([Environment.quot_kind] without
    [QuotType], which reads nothing). *)
Inductive qrole : Type := QRmk | QRlift | QRind.

Record grules : Type := mkgrules {
  gr_sing : gidx -> option sing_shape;
  gr_quot : gidx -> option qrole
}.

(** No reading: the machine is [ILLazyMachine]'s. *)
Definition gr_none : grules := {| gr_sing := fun _ => None; gr_quot := fun _ => None |}.

Definition ibranch : Type := list (aname * option il) * il.

(** The two outward calls, with their own fuel. *)
Record hooks : Type := mkhooks {
  hk_guard : nat -> gtab -> cinfo -> list il -> il -> tvalue -> list ibranch -> list tvalue -> option bool;
  hk_whnf  : nat -> gtab -> tvalue -> option tvalue
}.

(** Hooks that never answer (any hooks will do under [gr_none]). *)
Definition hk_none : hooks := {| hk_guard := fun _ _ _ _ _ _ _ _ => None; hk_whnf := fun _ _ _ => None |}.

(** [FCaseInvert] fires: ι on, the case Relevant, the inductive a
    singleton shape, the unique branch binding nothing: the number of
    indices and the branch body. *)
Definition sing_fires (F : flags) (gr : grules) (ci : cinfo) (brs : list ibranch) : option (nat * il) :=
  if f_iota F then
    match ci_rel_i ci with
    | Relevant =>
        match gr_sing gr (ci_ind_i ci) with
        | Some ss => match brs with [([], b)] => Some (ss_nidx ss, b) | _ => None end
        | None => None
        end
    | Irrelevant => None
    end
  else None.

(** The eliminator's matched position (Lean's [mk_pos]); the function is
    at position 3 for both ([arg_pos]). *)
Definition quot_pos (gr : grules) (a : tatom) : option nat :=
  match a with
  | TAid g => match gr_quot gr g with Some QRlift => Some 5 | Some QRind => Some 4 | _ => None end
  | _ => None
  end.

(** A [Quot.mk] spine with exactly three arguments: its third. *)
Definition quot_mk_arg (gr : grules) (w : tvalue) : option tvalue :=
  match w with
  | Taccu (TAid g) [_; _; m3] => match gr_quot gr g with Some QRmk => Some m3 | _ => None end
  | _ => None
  end.

(** ** 3b. The evaluator's calls (packet F: moved here from [ValueCall])

    The eleven functions of the evaluator ([eval] ... [grabrec]) and the
    deferred run of a global slot ([Egeval]), fuel removed: one call per
    function, [evresult] its result type.  [ValueCall] re-exports the
    names. *)

Inductive evcall : Type :=
| Eeval      (G : gtab) (t : IL.il) (env args : list tvalue)
| Eevargs    (G : gtab) (l : list IL.il) (env : list tvalue)
| Eevfields  (G : gtab) (t : IL.il) (k : nat) (env acc : list tvalue)
| Emkthunk   (G : gtab) (p : IL.il) (e : list tvalue)
| Emkthunks  (G : gtab) (ps : list IL.il) (e : list tvalue)
| Ebind_ctx  (G : gtab) (mask : list bool) (parv : list tvalue) (cx : list (aname * option IL.il)) (rf : list tvalue)
| Eapply     (G : gtab) (v : tvalue) (args : list tvalue)
| Egrab      (G : gtab) (fn : tvalue) (t : IL.il) (rho all : list tvalue) (skip : bool)
| Ebind_nest (G : gtab) (fn : tvalue) (t : IL.il) (env rest all : list tvalue) (skip : bool)
| Eenter_fix (G : gtab) (fn : tvalue) (mfix : list (aname * IL.il * nat * IL.il)) (rho : list tvalue)
               (i : nat) (all : list tvalue) (skip : bool)
| Egrabrec   (G : gtab) (fn : tvalue) (d : aname * IL.il * nat * IL.il) (rho all : list tvalue)
(** E2-il2: a global slot's deferred run.  The call carries the code
    function and the slot, not the code: [gcode g] is read when the call
    runs, i.e. when the slot's suspension is first forced (the kernel's
    [Table.lookup]/[value_of]).  Its body is the tail call
    [Eeval G (gcode g) [] []] ([ILLazyTree.kev_body]); its fuelled
    function [eval (pred n) G (gcode g) [] []]. *)
| Egeval     (G : gtab) (gcode : GIdx.gidx -> IL.il) (g : GIdx.gidx).

Definition evresult (c : evcall) : Type :=
  match c with
  | Eevargs _ _ _ | Eevfields _ _ _ _ _ => option (list tvalue)
  | Emkthunks _ _ _ | Ebind_ctx _ _ _ _ _ => list tvalue
  | _ => tvalue
  end.

(** The machine's two outward calls (ARCH-A; [hooks] answers them). *)
Inductive hkcall : Type :=
| HKguard (G : gtab) (ci : IL.cinfo) (pars : list IL.il) (pr : IL.il) (sc : tvalue)
          (brs : list ibranch) (env : list tvalue)
| HKwhnf  (G : gtab) (v : tvalue).

Definition hkresult (q : hkcall) : Type :=
  match q with HKguard _ _ _ _ _ _ _ => option bool | HKwhnf _ _ => option tvalue end.

Definition hkbot (q : hkcall) : hkresult q :=
  match q return hkresult q with HKguard _ _ _ _ _ _ _ => None | HKwhnf _ _ => None end.


(** The fuel-0 table: the clauses at fuel [0], the fuel-independent ones
    ([evargs _ []], [evfields _ _ 0], [apply _ v []]) included. *)
Definition evbot (c : evcall) : evresult c :=
  match c return evresult c with
  | Eeval _ _ _ _ => Tbot
  | Eevargs _ l _ => match l with nil => Some nil | _ => None end
  | Eevfields _ _ k _ acc => match k with 0 => Some acc | _ => None end
  | Emkthunk _ p e => botthunk p e
  | Emkthunks _ ps e => botthunks ps e
  | Ebind_ctx _ _ parv cx rf => bind_ctx_bot parv cx rf
  | Eapply _ v args => match args with nil => v | _ => Tbot end
  | Egrab _ _ _ _ _ _ | Ebind_nest _ _ _ _ _ _ _ | Eenter_fix _ _ _ _ _ _ _ | Egrabrec _ _ _ _ _
  | Egeval _ _ _ =>
      Tbot
  end.

(** The machine's call universe: its own calls and the hook calls. *)
Inductive mcall : Type := Mev (c : evcall) | Mhook (q : hkcall).

Definition mresult (x : mcall) : Type := match x with Mev c => evresult c | Mhook q => hkresult q end.

Definition mbot (x : mcall) : mresult x :=
  match x return mresult x with Mev c => evbot c | Mhook q => hkbot q end.

Definition is_Mev (x : mcall) : bool := match x with Mev _ => true | Mhook _ => false end.

(** A continuation transported along a type equation (the body's calls
    are generic in the call universe; at an instance whose equations are
    [eq_refl] it is the continuation itself, by [cbv]). *)
Definition kcast {T U R : Type} (e : T = U) (k : T -> R) : U -> R :=
  match e in _ = U' return U' -> R with eq_refl => k end.

(** The hooks as the answers to the machine's hook calls (at the caller's
    fuel [n]). *)
Definition hk_tab (hk : hooks) (n : nat) (x : mcall) : mresult x :=
  match x return mresult x with
  | Mev c => evbot c
  | Mhook (HKguard G ci pars pr sc brs env) => hk_guard hk n G ci pars pr sc brs env
  | Mhook (HKwhnf G v) => hk_whnf hk n G v
  end.


(** ** 4. The evaluator *)

Section Eval.
Variable F : flags.
Variable mr : mreadings.
Variable gr : grules.

Local Definition trd : readings := mr_rd mr.

(** The branch ι selects on the forced scrutinee [sc], if the rule fires
    ([ILMachine.istep_opt]'s [SWITCH] test). *)
Definition iota_br (ci : cinfo) (brs : list (list (aname * option il) * il)) (sc : tvalue)
  : option (list (aname * option il) * il) :=
  if f_iota F && tis_ctor sc && gidx_eqb (cr_ind trd (tctor_r sc)) (ci_ind_i ci) then
    match nth_error brs (cr_c trd (tctor_r sc)) with
    | Some br => if ctor_n_is sc (ci_npar_i ci) (iassum (fst br)) then Some br else None
    | None => None
    end
  else None.

(** [iota_br] with the arity test as a comparison of numbers (step 6's
    [ctor_n_is] read through [ctor_n_is_spec]; the proofs use this form). *)
Lemma iota_br_eq ci brs sc : iota_br ci brs sc =
  if f_iota F && tis_ctor sc && gidx_eqb (cr_ind trd (tctor_r sc)) (ci_ind_i ci) then
    match nth_error brs (cr_c trd (tctor_r sc)) with
    | Some br => if Nat.eqb (tctor_n sc) (ci_npar_i ci + iassum (fst br)) then Some br else None
    | None => None
    end
  else None.
Proof.
  unfold iota_br. destruct (_ && _ && _); [|reflexivity].
  destruct (nth_error _ _); [|reflexivity]. rewrite ctor_n_is_spec. reflexivity.
Qed.

(** Does the projection [p] fire on the forced scrutinee [sc]? *)
Definition proj_fires (p : gidx) (sc : tvalue) : bool :=
  f_proj F p && tis_ctor sc && gidx_eqb (cr_ind trd (tctor_r sc)) (pr_ind trd p) && Nat.eqb (cr_c trd (tctor_r sc)) 0.


(** The evaluator's one text (packet F): the body of every call, generic
    in the call universe.  [ret]: a value; [ocall c k]: the call [c], its
    value to [k]; [ohook q k]: a hook call; [olazy c k]: the call [c]
    suspended ([OPlazy]); [tail c]: a tail call, its value the caller's.
    Its two instances, by [cbv] (the same term up to the constructors of
    the universe): [mev_body] below (the machine's universe [mcall], whose
    depth-bounded reading [run] defines [eval] ... [grabrec]) and
    [ILLazyTree.kev_body] (the call tree the engines run).  The helpers
    are calls of the block (not local closures) so that the extracted
    evaluator allocates no closure per step, and no row's alternative is
    bound by a [let] (extracted OCaml would compute it eagerly); a [let]
    binds only a value every branch needs (the scrutinee), tested by
    [is_bot] (C47). *)
Section Gen.
Context {R : Type -> Type}
  (ret : forall {T : Type}, T -> R T)
  (ocall : forall {T : Type} (c : evcall), (evresult c -> R T) -> R T)
  (ohook : forall {T : Type} (q : hkcall), (hkresult q -> R T) -> R T)
  (olazy : forall {T : Type} (c : evcall), (Thunk.thunk (evresult c) -> R T) -> R T)
  (tail : forall c : evcall, R (evresult c)).

Arguments ret {T} _.
Arguments ocall {T} c _.
Arguments ohook {T} q _.
Arguments olazy {T} c _.

Local Abbreviation call c := (c) (only parsing).

(** [Icase]'s prologue after the field list: the branch body in the
    environment extended by the fields (and, with let binders, the
    context bound over the parameters' thunks). *)
Definition ev_case_tail_gen (G : gtab) (pars : list il) (ctx : list (aname * option il)) (b : il)
    (env args fields : list tvalue) : R tvalue :=
  if has_let ctx then
    ocall (call (Emkthunks G pars env)) (fun (pv : list tvalue) =>
    ocall (call (Ebind_ctx G (used_mask ctx (fvs 0 b)) pv ctx (List.rev fields))) (fun (bs : list tvalue) =>
    tail (Eeval G b (bs ++ env) args)))
  else tail (Eeval G b (List.rev_append fields env) args).

Definition ev_gen (ct : gtab -> list il -> list (aname * option il) -> il -> list tvalue -> list tvalue -> list tvalue -> R tvalue)
    (c : evcall) : R (evresult c) :=
  match c return R (evresult c) with
  | Eeval G t env args =>
    match t with
    | Irel i => match inth i env with Some v => tail (Eapply G v args) | None => ret Tbot end
    | Iatom g => match gget G g with Some v => tail (Eapply G v args) | None => if f_delta F g then ret Tbot else tail (Eapply G (Taccu (TAid g) nil) args) end
    | Iprod na A B =>
        ocall (call (Eeval G A env nil)) (fun (vA : tvalue) =>
        if is_bot vA then ret Tbot else tail (Eapply G (Tprod na vA (Tclos (Ilam na A B) env)) args))
    | Ilam _ _ _ => tail (Eapply G (Tclos t env) args)
    | Ilet na d A b =>
        if f_zeta F then
          ocall (call (Eeval G d env nil)) (fun (vd : tvalue) =>
          if is_bot vd then ret Tbot else tail (Eeval G b (vd :: env) args))
        else tail (Eapply G (Taccu (TAlet na d A b env) nil) args)
    | Iapp f a =>
        match ctor_head f with
        | Some r =>
            let sh := mr_shape mr r in
            let np := fst sh in
            let ar := snd sh in
            if spine_len_is t np ar then
              ocall (call (Eevfields G t ar env nil)) (fun (ofs : option (list tvalue)) =>
              match ofs with
              | Some fs => tail (Eapply G (Tblock r np t (tblock_env t ar env) fs) args)
              | None => ret Tbot
              end)
            else
              ocall (call (Eevargs G (snd (spine t)) env)) (fun (ovs : option (list tvalue)) =>
              match ovs with
              | Some vs => tail (Eeval G (Ictor r) env (vs ++ args))
              | None => ret Tbot
              end)
        | None =>
            ocall (call (Eeval G a env nil)) (fun (va : tvalue) =>
            if is_bot va then ret Tbot else tail (Eeval G f env (va :: args)))
        end
    | Ictor r =>
        if (let sh := mr_shape mr r in Nat.eqb (fst sh + snd sh) 0) then tail (Eapply G (Tblock r 0 t nil nil) args)
        else tail (Eapply G (Taccu (TActor r) nil) args)
    | Icase ci pars pr c brs =>
        ocall (call (Eeval G c env nil)) (fun (v0 : tvalue) =>
        let sc := force_val v0 in
        if is_bot sc then ret Tbot else
        match iota_br ci brs sc with
        | Some (ctx, b) =>
            let npar := ci_npar_i ci in
            match sc with
            | Tblock _ np bt prho fs =>
                if Nat.leb np npar then ct G pars ctx b env args (skipn (npar - np) fs)
                else
                  ocall (call (Emkthunks G (skipn npar (tblock_pars np bt)) prho)) (fun (ths : list tvalue) =>
                  ct G pars ctx b env args (ths ++ fs))
            | Taccu _ cargs => ct G pars ctx b env args (skipn npar cargs)
            | _ => ct G pars ctx b env args nil
            end
        | None =>
            (* T1 ([FCaseInvert]) *)
            match sing_fires F gr ci brs with
            | Some (nidx, b) =>
                match nidx with
                | O => tail (Eeval G b env args)
                | S _ =>
                    ohook (HKguard G ci pars pr sc brs env) (fun (ob : option bool) =>
                    match ob with
                    | Some true => tail (Eeval G b env args)
                    | Some false => tail (Eapply G (Taccu (TAswitch ci pars pr sc brs env) nil) args)
                    | None => ret Tbot
                    end)
                end
            | None => tail (Eapply G (Taccu (TAswitch ci pars pr sc brs env) nil) args)
            end
        end)
    | Iproj p c =>
        ocall (call (Eeval G c env nil)) (fun (v0 : tvalue) =>
        let sc := force_val v0 in
        if is_bot sc then ret Tbot else
        if proj_fires p sc then
          let i := pr_npars (trd) p + pr_arg (trd) p in
          match sc with
          | Tblock _ np bt prho fs =>
              if Nat.ltb i np then
                match nth_error (tblock_pars np bt) i with
                | Some q => ocall (call (Emkthunk G q prho)) (fun (th : tvalue) => tail (Eapply G th args))
                | None => tail (Eapply G (Taccu (TAproj p sc) nil) args)
                end
              else
                match nth_error fs (i - np) with
                | Some a => tail (Eapply G a args)
                | None => tail (Eapply G (Taccu (TAproj p sc) nil) args)
                end
          | Taccu _ cargs =>
              match nth_error cargs i with
              | Some a => tail (Eapply G a args)
              | None => tail (Eapply G (Taccu (TAproj p sc) nil) args)
              end
          | _ => tail (Eapply G (Taccu (TAproj p sc) nil) args)
          end
        else tail (Eapply G (Taccu (TAproj p sc) nil) args))
    | Ifix mfix i => tail (Eapply G (Tfix mfix env i) args)
    | Ithunk p => ocall (call (Emkthunk G p env)) (fun (th : tvalue) => tail (Eapply G th args))
    | Iforce p => ocall (call (Eeval G p env nil)) (fun (v : tvalue) => tail (Eapply G (force_val v) args))
    end
  | Eevargs G l env =>
    match l with
    | nil => ret (Some nil)
    | a :: l' =>
        ocall (call (Eeval G a env nil)) (fun (v : tvalue) =>
        if is_bot v then ret None
        else ocall (call (Eevargs G l' env)) (fun (ovs : option (list tvalue)) =>
             ret (match ovs with Some vs => Some (v :: vs) | None => None end)))
    end
  | Eevfields G t k env acc =>
    match k with
    | O => ret (Some acc)
    | S k' =>
        match t with
        | Iapp f a =>
            ocall (call (Eeval G a env nil)) (fun (v : tvalue) =>
            if is_bot v then ret None else tail (Eevfields G f k' env (v :: acc)))
        | _ => ret None
        end
    end
  | Emkthunk G p e =>
      olazy (call (Eeval G p e nil)) (fun (th : Thunk.thunk tvalue) =>
      ret (Tthunk (None, p, e) (Thunk.delay (fun _ => force_val (Thunk.force th)))))
  | Emkthunks G ps e =>
    match ps with
    | nil => ret nil
    | p :: ps' =>
        ocall (call (Emkthunk G p e)) (fun (th : tvalue) =>
        ocall (call (Emkthunks G ps' e)) (fun (ths : list tvalue) => ret (th :: ths)))
    end
  | Ebind_ctx G mask parv cx rf =>
    match cx with
    | nil => ret nil
    | (_, Some bd) :: cx' =>
        ocall (call (Ebind_ctx G (tl mask) parv cx' rf)) (fun (s : list tvalue) =>
        if hd false mask then ocall (call (Emkthunk G bd (s ++ List.rev parv))) (fun (th : tvalue) => ret (th :: s))
        else ret (botthunk bd (s ++ List.rev parv) :: s))
    | (_, None) :: cx' =>
        match rf with
        | a :: rf' => ocall (call (Ebind_ctx G (tl mask) parv cx' rf')) (fun (s : list tvalue) => ret (a :: s))
        | nil => ret nil
        end
    end
  | Eapply G v args =>
    match args with
    | nil => ret v
    | _ :: _ =>
      match v with
      | Tthunk _ th => tail (Eapply G (Thunk.force th) args)
      | Tclos t rho => tail (Egrab G v t rho args false)
      | Tfix mfix rho i => tail (Eenter_fix G v mfix rho i args false)
      | Tpap f pargs skip =>
          match f with
          | Tclos t rho =>
              if skip then tail (Eeval G (tnest_body t) rho (pargs ++ args))
              else tail (Egrab G f t rho (pargs ++ args) false)
          | Tfix mfix rho i => tail (Eenter_fix G f mfix rho i (pargs ++ args) skip)
          | _ => ret Tbot
          end
      | Tblock r np bt prho fs =>
          ocall (call (Emkthunks G (tblock_pars np bt) prho)) (fun (ths : list tvalue) =>
          ret (Taccu (TActor r) (ths ++ fs ++ args)))
      | Tprod _ _ _ => ret (Taccu (TAapp v) args)
      | Taccu a old =>
          (* T2 ([quot_reduce_rec]) *)
          match quot_pos gr a with
          | Some p =>
              match nth_error (old ++ args) p, nth_error (old ++ args) 3 with
              | Some node, Some fn =>
                  ohook (HKwhnf G node) (fun (ow : option tvalue) =>
                  match ow with
                  | Some w =>
                      match quot_mk_arg gr w with
                      | Some m3 => tail (Eapply G fn (m3 :: skipn (S p) (old ++ args)))
                      | None => ret (Taccu a (old ++ args))
                      end
                  | None => ret Tbot
                  end)
              | _, _ => ret (Taccu a (old ++ args))
              end
          | None => ret (Taccu a (old ++ args))
          end
      | Tbot => ret Tbot
      end
    end
  | Egrab G fn t rho all skip =>
    match t with
    | Ilam _ _ _ => if f_beta F then tail (Ebind_nest G fn t rho all all skip) else ret (Taccu (TAclos fn) all)
    | _ => tail (Eeval G t rho all)
    end
  | Ebind_nest G fn t env rest all skip =>
    match t with
    | Ilam _ _ b =>
        match rest with
        | a :: rest' => tail (Ebind_nest G fn b (a :: env) rest' all skip)
        | nil => ret (Tpap fn all skip)
        end
    | _ => tail (Eeval G t env rest)
    end
  | Eenter_fix G fn mfix rho i all skip =>
    match nth_error mfix i with
    | None => ret Tbot
    | Some d =>
        if skip then tail (Egrab G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true)
        else
          let r := fd_rarg d in
          if f_fix F && fd_rel_ok d && Nat.ltb r (length all) then
            match nth_error all r with
            | Some (Tthunk _ th) =>
                let w := Thunk.force th in
                if is_bot w then ret Tbot
                else tail (Egrabrec G fn d (tfix_env_from mfix rho (length mfix)) (treplace r w all))
            | Some _ => tail (Egrabrec G fn d (tfix_env_from mfix rho (length mfix)) all)
            | None => ret Tbot
            end
          else tail (Egrabrec G fn d (tfix_env_from mfix rho (length mfix)) all)
    end
  | Egrabrec G fn d rho all =>
    let r := fd_rarg d in
    let t := fd_body d in
    if f_fix F && fd_rel_ok d && Nat.ltb r (length all) &&
       match nth_error all r with Some a => tis_ctor a | None => false end then
      if f_beta F || Nat.eqb (tnest_arity t) 0 then tail (Egrab G fn t rho all true)
      else ret (Taccu (TAclos (Tclos t rho)) all)
    else if Nat.leb (length all) r then ret (Tpap fn all false)
    else
      match nth_error all r with
      | Some recarg => ret (Taccu (TAfix recarg (Tpap fn (firstn r all) true)) (skipn (S r) all))
      | None => ret Tbot
      end
  | Egeval G gcode g => tail (Eeval G (gcode g) nil nil)
  end.

End Gen.

End Eval.

(** ** 5. The fuelled machine: the depth-bounded reading of the body

    [mev_body]: the text at the machine's universe.  [run n c]: the call
    [c] at depth [n] ([PartialLazyFuel.f_depth_ext]: an own call at [n - 1],
    a hook call answered by [hk] at [n - 1], [evbot] at depth [0]).  The
    eleven functions are [run] at their calls, sealed behind [MACHINE]: no
    proof unfolds them; their clauses are the equation lemmas [eval_0],
    [eval_rel_S] ... (the former [Fixpoint]s' rows, verbatim). *)

Definition mev_case_tail : gtab -> list il -> list (aname * option il) -> il -> list tvalue -> list tvalue -> list tvalue -> lorec mcall mresult tvalue :=
  Eval cbv beta delta [ev_case_tail_gen] in
  @ev_case_tail_gen (lorec mcall mresult) (fun T c k => @o_rec mcall mresult T (Mev c) k)
    (fun c => @o_tail mcall mresult (evresult c) (Mev c) eq_refl).

Definition mev_body (F : flags) (mr : mreadings) (gr : grules) : forall c : evcall, lorec mcall mresult (evresult c) :=
  Eval cbv beta delta [ev_gen] in
  @ev_gen F mr gr (lorec mcall mresult) (@o_ret mcall mresult)
    (fun T c k => @o_rec mcall mresult T (Mev c) k)
    (fun T q k => @o_rec mcall mresult T (Mhook q) k)
    (fun T c k => @o_lazy mcall mresult T LDepth (Mev c) k)
    (fun c => @o_tail mcall mresult (evresult c) (Mev c) eq_refl)
    mev_case_tail.

(** The body on the whole universe (a hook call has no body: the hooks
    answer it, [hk_tab]). *)
Definition ev_f (F : flags) (mr : mreadings) (gr : grules) (x : mcall) : lorec mcall mresult (mresult x) :=
  match x return lorec mcall mresult (mresult x) with
  | Mev c => mev_body F mr gr c
  | Mhook q => o_ret (hkbot q)
  end.

Module Type MACHINE.
Parameter run : flags -> mreadings -> grules -> hooks -> nat -> forall c : evcall, evresult c.
Axiom run_def : forall F mr gr hk n c,
  run F mr gr hk n c = f_depth_ext (ev_f F mr gr) mbot is_Mev (hk_tab hk) mbot n (Mev c).

Parameter eval : flags -> mreadings -> grules -> hooks -> nat -> gtab -> il -> list tvalue -> list tvalue -> tvalue.
Parameter evargs : flags -> mreadings -> grules -> hooks -> nat -> gtab -> list il -> list tvalue -> option (list tvalue).
Parameter evfields : flags -> mreadings -> grules -> hooks -> nat -> gtab -> il -> nat -> list tvalue -> list tvalue -> option (list tvalue).
Parameter mkthunk : flags -> mreadings -> grules -> hooks -> nat -> gtab -> il -> list tvalue -> tvalue.
Parameter mkthunks : flags -> mreadings -> grules -> hooks -> nat -> gtab -> list il -> list tvalue -> list tvalue.
Parameter bind_ctx : flags -> mreadings -> grules -> hooks -> nat -> gtab -> list bool -> list tvalue -> list (aname * option il) -> list tvalue -> list tvalue.
Parameter apply : flags -> mreadings -> grules -> hooks -> nat -> gtab -> tvalue -> list tvalue -> tvalue.
Parameter grab : flags -> mreadings -> grules -> hooks -> nat -> gtab -> tvalue -> il -> list tvalue -> list tvalue -> bool -> tvalue.
Parameter bind_nest : flags -> mreadings -> grules -> hooks -> nat -> gtab -> tvalue -> il -> list tvalue -> list tvalue -> list tvalue -> bool -> tvalue.
Parameter enter_fix : flags -> mreadings -> grules -> hooks -> nat -> gtab -> tvalue -> list (aname * il * nat * il) -> list tvalue -> nat -> list tvalue -> bool -> tvalue.
Parameter grabrec : flags -> mreadings -> grules -> hooks -> nat -> gtab -> tvalue -> aname * il * nat * il -> list tvalue -> list tvalue -> tvalue.

Axiom eval_def : forall F mr gr hk n G t env args, eval F mr gr hk n G t env args = run F mr gr hk n (Eeval G t env args).
Axiom evargs_def : forall F mr gr hk n G l env, evargs F mr gr hk n G l env = run F mr gr hk n (Eevargs G l env).
Axiom evfields_def : forall F mr gr hk n G t k env acc, evfields F mr gr hk n G t k env acc = run F mr gr hk n (Eevfields G t k env acc).
Axiom mkthunk_def : forall F mr gr hk n G p e, mkthunk F mr gr hk n G p e = run F mr gr hk n (Emkthunk G p e).
Axiom mkthunks_def : forall F mr gr hk n G ps e, mkthunks F mr gr hk n G ps e = run F mr gr hk n (Emkthunks G ps e).
Axiom bind_ctx_def : forall F mr gr hk n G mask parv cx rf, bind_ctx F mr gr hk n G mask parv cx rf = run F mr gr hk n (Ebind_ctx G mask parv cx rf).
Axiom apply_def : forall F mr gr hk n G v args, apply F mr gr hk n G v args = run F mr gr hk n (Eapply G v args).
Axiom grab_def : forall F mr gr hk n G fn t rho all skip, grab F mr gr hk n G fn t rho all skip = run F mr gr hk n (Egrab G fn t rho all skip).
Axiom bind_nest_def : forall F mr gr hk n G fn t env rest all skip, bind_nest F mr gr hk n G fn t env rest all skip = run F mr gr hk n (Ebind_nest G fn t env rest all skip).
Axiom enter_fix_def : forall F mr gr hk n G fn mfix rho i all skip, enter_fix F mr gr hk n G fn mfix rho i all skip = run F mr gr hk n (Eenter_fix G fn mfix rho i all skip).
Axiom grabrec_def : forall F mr gr hk n G fn d rho all, grabrec F mr gr hk n G fn d rho all = run F mr gr hk n (Egrabrec G fn d rho all).
Axiom geval_def : forall F mr gr hk n G gcode g, run F mr gr hk n (Egeval G gcode g) = eval F mr gr hk (pred n) G (gcode g) nil nil.

(** The fields a fired branch binds, after the parameters (the inline
    [let fields] of the [Icase] row). *)
Definition case_fields F mr gr hk n G (npar : nat) (sc : tvalue) : list tvalue :=
  match sc with
  | Tblock _ np bt prho fs =>
      if Nat.leb np npar then skipn (npar - np) fs
      else mkthunks F mr gr hk n G (skipn npar (tblock_pars np bt)) prho ++ fs
  | Taccu _ cargs => skipn npar cargs
  | _ => nil
  end.

Axiom eval_0 : forall F mr gr hk G t env args, eval F mr gr hk 0 G t env args = Tbot.
Axiom evargs_nil : forall F mr gr hk n G env, evargs F mr gr hk n G nil env = Some nil.
Axiom evargs_0 : forall F mr gr hk G a l env, evargs F mr gr hk 0 G (a :: l) env = None.
Axiom evfields_O : forall F mr gr hk n G t env acc, evfields F mr gr hk n G t 0 env acc = Some acc.
Axiom evfields_0 : forall F mr gr hk G t k env acc, evfields F mr gr hk 0 G t (S k) env acc = None.
Axiom mkthunk_0 : forall F mr gr hk G p e, mkthunk F mr gr hk 0 G p e = botthunk p e.
Axiom mkthunk_S : forall F mr gr hk n G p e, mkthunk F mr gr hk (S n) G p e = Tthunk (None, p, e) (Thunk.delay (fun _ => force_val (eval F mr gr hk n G p e nil))).
Axiom mkthunks_0 : forall F mr gr hk G ps e, mkthunks F mr gr hk 0 G ps e = botthunks ps e.
Axiom mkthunks_S_nil : forall F mr gr hk n G e, mkthunks F mr gr hk (S n) G nil e = nil.
Axiom bind_ctx_0 : forall F mr gr hk G mask parv cx rf, bind_ctx F mr gr hk 0 G mask parv cx rf = bind_ctx_bot parv cx rf.
Axiom bind_ctx_S_nil : forall F mr gr hk n G mask parv rf, bind_ctx F mr gr hk (S n) G mask parv nil rf = nil.
Axiom bind_ctx_S_ass_nil : forall F mr gr hk n G mask parv na cx, bind_ctx F mr gr hk (S n) G mask parv ((na, None) :: cx) nil = nil.
Axiom apply_nil : forall F mr gr hk n G v, apply F mr gr hk n G v nil = v.
Axiom apply_0 : forall F mr gr hk G v a args, apply F mr gr hk 0 G v (a :: args) = Tbot.
Axiom grab_0 : forall F mr gr hk G fn t rho all skip, grab F mr gr hk 0 G fn t rho all skip = Tbot.
Axiom bind_nest_0 : forall F mr gr hk G fn t env rest all skip, bind_nest F mr gr hk 0 G fn t env rest all skip = Tbot.
Axiom enter_fix_0 : forall F mr gr hk G fn mfix rho i all skip, enter_fix F mr gr hk 0 G fn mfix rho i all skip = Tbot.
Axiom grabrec_0 : forall F mr gr hk G fn d rho all, grabrec F mr gr hk 0 G fn d rho all = Tbot.
Axiom evargs_S : forall F mr gr hk n G a l env, evargs F mr gr hk (S n) G (a :: l) env =
  if is_bot (eval F mr gr hk n G a env []) then None
  else match evargs F mr gr hk n G l env with Some vs => Some (eval F mr gr hk n G a env [] :: vs) | None => None end.
Axiom evfields_S : forall F mr gr hk n G t k env acc, evfields F mr gr hk (S n) G t (S k) env acc =
  match t with
  | Iapp f a => if is_bot (eval F mr gr hk n G a env []) then None else evfields F mr gr hk n G f k env (eval F mr gr hk n G a env [] :: acc)
  | _ => None
  end.
Axiom mkthunks_S : forall F mr gr hk n G p ps e, mkthunks F mr gr hk (S n) G (p :: ps) e = mkthunk F mr gr hk n G p e :: mkthunks F mr gr hk n G ps e.
Axiom bind_ctx_S_let : forall F mr gr hk n G mask parv na bd cx rf, bind_ctx F mr gr hk (S n) G mask parv ((na, Some bd) :: cx) rf =
  (if hd false mask then mkthunk F mr gr hk n G bd (bind_ctx F mr gr hk n G (tl mask) parv cx rf ++ List.rev parv)
   else botthunk bd (bind_ctx F mr gr hk n G (tl mask) parv cx rf ++ List.rev parv)) :: bind_ctx F mr gr hk n G (tl mask) parv cx rf.
Axiom bind_ctx_S_ass : forall F mr gr hk n G mask parv na cx a rf, bind_ctx F mr gr hk (S n) G mask parv ((na, None) :: cx) (a :: rf) =
  a :: bind_ctx F mr gr hk n G (tl mask) parv cx rf.
Axiom apply_S : forall F mr gr hk n G v a args, apply F mr gr hk (S n) G v (a :: args) =
  match v with
  | Tthunk _ th => apply F mr gr hk n G (Thunk.force th) (a :: args)
  | Tclos t rho => grab F mr gr hk n G v t rho (a :: args) false
  | Tfix mfix rho i => enter_fix F mr gr hk n G v mfix rho i (a :: args) false
  | Tpap f pargs skip =>
      match f with
      | Tclos t rho => if skip then eval F mr gr hk n G (tnest_body t) rho (pargs ++ a :: args)
                       else grab F mr gr hk n G f t rho (pargs ++ a :: args) false
      | Tfix mfix rho i => enter_fix F mr gr hk n G f mfix rho i (pargs ++ a :: args) skip
      | _ => Tbot
      end
  | Tblock r np bt prho fs => Taccu (TActor r) (mkthunks F mr gr hk n G (tblock_pars np bt) prho ++ fs ++ a :: args)
  | Tprod _ _ _ => Taccu (TAapp v) (a :: args)
  | Taccu a0 old =>
      match quot_pos gr a0 with
      | Some p =>
          match nth_error (old ++ a :: args) p, nth_error (old ++ a :: args) 3 with
          | Some node, Some fn =>
              match hk_whnf hk n G node with
              | Some w =>
                  match quot_mk_arg gr w with
                  | Some m3 => apply F mr gr hk n G fn (m3 :: skipn (S p) (old ++ a :: args))
                  | None => Taccu a0 (old ++ a :: args)
                  end
              | None => Tbot
              end
          | _, _ => Taccu a0 (old ++ a :: args)
          end
      | None => Taccu a0 (old ++ a :: args)
      end
  | Tbot => Tbot
  end.
Axiom grab_S : forall F mr gr hk n G fn t rho all skip, grab F mr gr hk (S n) G fn t rho all skip =
  match t with
  | Ilam _ _ _ => if f_beta F then bind_nest F mr gr hk n G fn t rho all all skip else Taccu (TAclos fn) all
  | _ => eval F mr gr hk n G t rho all
  end.
Axiom bind_nest_S : forall F mr gr hk n G fn t env rest all skip, bind_nest F mr gr hk (S n) G fn t env rest all skip =
  match t with
  | Ilam _ _ b =>
      match rest with
      | a :: rest' => bind_nest F mr gr hk n G fn b (a :: env) rest' all skip
      | nil => Tpap fn all skip
      end
  | _ => eval F mr gr hk n G t env rest
  end.
Axiom enter_fix_S : forall F mr gr hk n G fn mfix rho i all skip, enter_fix F mr gr hk (S n) G fn mfix rho i all skip =
  match nth_error mfix i with
  | None => Tbot
  | Some d =>
      if skip then grab F mr gr hk n G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true
      else
        if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) then
          match nth_error all (fd_rarg d) with
          | Some (Tthunk _ th) =>
              if is_bot (Thunk.force th) then Tbot
              else grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) (treplace (fd_rarg d) (Thunk.force th) all)
          | Some _ => grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) all
          | None => Tbot
          end
        else grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) all
  end.
Axiom grabrec_S : forall F mr gr hk n G fn d rho all, grabrec F mr gr hk (S n) G fn d rho all =
  if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) &&
     match nth_error all (fd_rarg d) with Some a => tis_ctor a | None => false end then
    if f_beta F || Nat.eqb (tnest_arity (fd_body d)) 0 then grab F mr gr hk n G fn (fd_body d) rho all true
    else Taccu (TAclos (Tclos (fd_body d) rho)) all
  else if Nat.leb (length all) (fd_rarg d) then Tpap fn all false
  else
    match nth_error all (fd_rarg d) with
    | Some recarg => Taccu (TAfix recarg (Tpap fn (firstn (fd_rarg d) all) true)) (skipn (S (fd_rarg d)) all)
    | None => Tbot
    end.
Axiom eval_case_S : forall F mr gr hk n G ci pars pr c brs env args,
  eval F mr gr hk (S n) G (Icase ci pars pr c brs) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  match iota_br F mr ci brs (force_val (eval F mr gr hk n G c env [])) with
  | Some (ctx, b) =>
      if has_let ctx then
        eval F mr gr hk n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx
                           (List.rev (case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env [])))) ++ env) args
      else eval F mr gr hk n G b (List.rev_append (case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env []))) env) args
  | None =>
      match sing_fires F gr ci brs with
      | Some (nidx, b) =>
          match nidx with
          | O => eval F mr gr hk n G b env args
          | S _ =>
              match hk_guard hk n G ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env with
              | Some true => eval F mr gr hk n G b env args
              | Some false => apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
              | None => Tbot
              end
          end
      | None => apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
      end
  end.
Axiom eval_proj_S : forall F mr gr hk n G p c env args,
  eval F mr gr hk (S n) G (Iproj p c) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  if proj_fires F mr p (force_val (eval F mr gr hk n G c env [])) then
    match force_val (eval F mr gr hk n G c env []) with
    | Tblock _ np bt prho fs =>
        if Nat.ltb (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) np then
          match nth_error (tblock_pars np bt) (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
          | Some q => apply F mr gr hk n G (mkthunk F mr gr hk n G q prho) args
          | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
        else
          match nth_error fs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p - np) with
          | Some a => apply F mr gr hk n G a args
          | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
    | Taccu _ cargs =>
        match nth_error cargs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
        | Some a => apply F mr gr hk n G a args
        | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
        end
    | _ => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
    end
  else apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args.
Axiom eval_app_S : forall F mr gr hk n G f a env args,
  eval F mr gr hk (S n) G (Iapp f a) env args =
  match ctor_head f with
  | Some r =>
      if Nat.eqb (spine_len (Iapp f a)) (mr_npars mr r + mr_arity mr r) then
        match evfields F mr gr hk n G (Iapp f a) (mr_arity mr r) env nil with
        | Some fs => apply F mr gr hk n G (Tblock r (mr_npars mr r) (Iapp f a)
                                       (tblock_env (Iapp f a) (mr_arity mr r) env) fs) args
        | None => Tbot
        end
      else
        match evargs F mr gr hk n G (snd (spine (Iapp f a))) env with
        | Some vs => eval F mr gr hk n G (Ictor r) env (vs ++ args)
        | None => Tbot
        end
  | None =>
      if is_bot (eval F mr gr hk n G a env nil) then Tbot else eval F mr gr hk n G f env (eval F mr gr hk n G a env nil :: args)
  end.
Axiom eval_rel_S : forall F mr gr hk n G i env args, eval F mr gr hk (S n) G (Irel i) env args =
  match inth i env with Some v => apply F mr gr hk n G v args | None => Tbot end.
Axiom eval_atom_S : forall F mr gr hk n G g env args, eval F mr gr hk (S n) G (Iatom g) env args =
  match gget G g with Some v => apply F mr gr hk n G v args | None => if f_delta F g then Tbot else apply F mr gr hk n G (Taccu (TAid g) nil) args end.
Axiom eval_prod_S : forall F mr gr hk n G na A B env args, eval F mr gr hk (S n) G (Iprod na A B) env args =
  if is_bot (eval F mr gr hk n G A env nil) then Tbot
  else apply F mr gr hk n G (Tprod na (eval F mr gr hk n G A env nil) (Tclos (Ilam na A B) env)) args.
Axiom eval_lam_S : forall F mr gr hk n G na A b env args, eval F mr gr hk (S n) G (Ilam na A b) env args =
  apply F mr gr hk n G (Tclos (Ilam na A b) env) args.
Axiom eval_let_S : forall F mr gr hk n G na d A b env args, eval F mr gr hk (S n) G (Ilet na d A b) env args =
  if f_zeta F then
    if is_bot (eval F mr gr hk n G d env nil) then Tbot else eval F mr gr hk n G b (eval F mr gr hk n G d env nil :: env) args
  else apply F mr gr hk n G (Taccu (TAlet na d A b env) nil) args.
Axiom eval_ctor_S : forall F mr gr hk n G r env args, eval F mr gr hk (S n) G (Ictor r) env args =
  if Nat.eqb (mr_npars mr r + mr_arity mr r) 0 then apply F mr gr hk n G (Tblock r 0 (Ictor r) nil nil) args
  else apply F mr gr hk n G (Taccu (TActor r) nil) args.
Axiom eval_fix_S : forall F mr gr hk n G mfix i env args, eval F mr gr hk (S n) G (Ifix mfix i) env args =
  apply F mr gr hk n G (Tfix mfix env i) args.
Axiom eval_thunk_S : forall F mr gr hk n G p env args, eval F mr gr hk (S n) G (Ithunk p) env args =
  apply F mr gr hk n G (mkthunk F mr gr hk n G p env) args.
Axiom eval_force_S : forall F mr gr hk n G p env args, eval F mr gr hk (S n) G (Iforce p) env args =
  apply F mr gr hk n G (force_val (eval F mr gr hk n G p env nil)) args.
End MACHINE.

(** [<:], not [:]: the vm_compute tests ([LazyEngineTests], [LazyEngineEdgeTests],
    [EngineDriverTests], [ValueDriverTests], the bench files) compute [reduce] through
    [whnf]/[eval], which an opaque seal would block.  The proofs see the machine only
    through [MACHINE]'s equations: [Global Opaque] below keeps [cbn]/[simpl]/unification
    from unfolding the definitions (F-PLAN §3's fallback); every consumer was checked
    with the opaque seal [M : MACHINE] (gate record WP-urp-f1.md). *)
Module M <: MACHINE.
Definition run F mr gr hk n (c : evcall) : evresult c :=
  f_depth_ext (ev_f F mr gr) mbot is_Mev (hk_tab hk) mbot n (Mev c).
Lemma run_def : forall F mr gr hk n c,
  run F mr gr hk n c = f_depth_ext (ev_f F mr gr) mbot is_Mev (hk_tab hk) mbot n (Mev c).
Proof. reflexivity. Qed.

Definition eval F mr gr hk n G t env args : tvalue := run F mr gr hk n (Eeval G t env args).
Definition evargs F mr gr hk n G l env : option (list tvalue) := run F mr gr hk n (Eevargs G l env).
Definition evfields F mr gr hk n G t k env acc : option (list tvalue) := run F mr gr hk n (Eevfields G t k env acc).
Definition mkthunk F mr gr hk n G p e : tvalue := run F mr gr hk n (Emkthunk G p e).
Definition mkthunks F mr gr hk n G ps e : list tvalue := run F mr gr hk n (Emkthunks G ps e).
Definition bind_ctx F mr gr hk n G mask parv cx rf : list tvalue := run F mr gr hk n (Ebind_ctx G mask parv cx rf).
Definition apply F mr gr hk n G v args : tvalue := run F mr gr hk n (Eapply G v args).
Definition grab F mr gr hk n G fn t rho all skip : tvalue := run F mr gr hk n (Egrab G fn t rho all skip).
Definition bind_nest F mr gr hk n G fn t env rest all skip : tvalue := run F mr gr hk n (Ebind_nest G fn t env rest all skip).
Definition enter_fix F mr gr hk n G fn mfix rho i all skip : tvalue := run F mr gr hk n (Eenter_fix G fn mfix rho i all skip).
Definition grabrec F mr gr hk n G fn d rho all : tvalue := run F mr gr hk n (Egrabrec G fn d rho all).

Lemma eval_def : forall F mr gr hk n G t env args, eval F mr gr hk n G t env args = run F mr gr hk n (Eeval G t env args).
Proof. reflexivity. Qed.
Lemma evargs_def : forall F mr gr hk n G l env, evargs F mr gr hk n G l env = run F mr gr hk n (Eevargs G l env).
Proof. reflexivity. Qed.
Lemma evfields_def : forall F mr gr hk n G t k env acc, evfields F mr gr hk n G t k env acc = run F mr gr hk n (Eevfields G t k env acc).
Proof. reflexivity. Qed.
Lemma mkthunk_def : forall F mr gr hk n G p e, mkthunk F mr gr hk n G p e = run F mr gr hk n (Emkthunk G p e).
Proof. reflexivity. Qed.
Lemma mkthunks_def : forall F mr gr hk n G ps e, mkthunks F mr gr hk n G ps e = run F mr gr hk n (Emkthunks G ps e).
Proof. reflexivity. Qed.
Lemma bind_ctx_def : forall F mr gr hk n G mask parv cx rf, bind_ctx F mr gr hk n G mask parv cx rf = run F mr gr hk n (Ebind_ctx G mask parv cx rf).
Proof. reflexivity. Qed.
Lemma apply_def : forall F mr gr hk n G v args, apply F mr gr hk n G v args = run F mr gr hk n (Eapply G v args).
Proof. reflexivity. Qed.
Lemma grab_def : forall F mr gr hk n G fn t rho all skip, grab F mr gr hk n G fn t rho all skip = run F mr gr hk n (Egrab G fn t rho all skip).
Proof. reflexivity. Qed.
Lemma bind_nest_def : forall F mr gr hk n G fn t env rest all skip, bind_nest F mr gr hk n G fn t env rest all skip = run F mr gr hk n (Ebind_nest G fn t env rest all skip).
Proof. reflexivity. Qed.
Lemma enter_fix_def : forall F mr gr hk n G fn mfix rho i all skip, enter_fix F mr gr hk n G fn mfix rho i all skip = run F mr gr hk n (Eenter_fix G fn mfix rho i all skip).
Proof. reflexivity. Qed.
Lemma grabrec_def : forall F mr gr hk n G fn d rho all, grabrec F mr gr hk n G fn d rho all = run F mr gr hk n (Egrabrec G fn d rho all).
Proof. reflexivity. Qed.

Definition case_fields F mr gr hk n G (npar : nat) (sc : tvalue) : list tvalue :=
  match sc with
  | Tblock _ np bt prho fs =>
      if Nat.leb np npar then skipn (npar - np) fs
      else mkthunks F mr gr hk n G (skipn npar (tblock_pars np bt)) prho ++ fs
  | Taccu _ cargs => skipn npar cargs
  | _ => nil
  end.

(** The clauses: [run] at [S n] is the body read with own calls at [n]
    ([f_depth_ext] at [S n] is definitional); the leaves meet after a case
    on the scrutinees the body tests (the calls' values, the hooks'
    answers, the clause's own). *)
Ltac unf := unfold eval, evargs, evfields, mkthunk, mkthunks, bind_ctx, apply, grab, bind_nest, enter_fix, grabrec, run, case_fields in *.
Ltac push := try unfold mev_case_tail; unfold trd in *; cbn [f_depth_ext interp lsel ev_f mev_body mev_case_tail rtab is_Mev hk_tab mbot evbot hkbot].
Ltac dcase := match goal with |- context [match ?x with _ => _ end] => destruct x end.
Ltac go := intros; unf; push; repeat (first [reflexivity | dcase]; push).

Lemma eval_0 : forall F mr gr hk G t env args, eval F mr gr hk 0 G t env args = Tbot.
Proof. go. Qed.
Lemma evargs_nil : forall F mr gr hk n G env, evargs F mr gr hk n G nil env = Some nil.
Proof. intros; destruct n; reflexivity. Qed.
Lemma evargs_0 : forall F mr gr hk G a l env, evargs F mr gr hk 0 G (a :: l) env = None.
Proof. go. Qed.
Lemma evfields_O : forall F mr gr hk n G t env acc, evfields F mr gr hk n G t 0 env acc = Some acc.
Proof. intros; destruct n; reflexivity. Qed.
Lemma evfields_0 : forall F mr gr hk G t k env acc, evfields F mr gr hk 0 G t (S k) env acc = None.
Proof. go. Qed.
Lemma mkthunk_0 : forall F mr gr hk G p e, mkthunk F mr gr hk 0 G p e = botthunk p e.
Proof. go. Qed.
Lemma mkthunk_S : forall F mr gr hk n G p e, mkthunk F mr gr hk (S n) G p e = Tthunk (None, p, e) (Thunk.delay (fun _ => force_val (eval F mr gr hk n G p e nil))).
Proof. go. Qed.
Lemma mkthunks_0 : forall F mr gr hk G ps e, mkthunks F mr gr hk 0 G ps e = botthunks ps e.
Proof. go. Qed.
Lemma mkthunks_S_nil : forall F mr gr hk n G e, mkthunks F mr gr hk (S n) G nil e = nil.
Proof. go. Qed.
Lemma bind_ctx_0 : forall F mr gr hk G mask parv cx rf, bind_ctx F mr gr hk 0 G mask parv cx rf = bind_ctx_bot parv cx rf.
Proof. go. Qed.
Lemma bind_ctx_S_nil : forall F mr gr hk n G mask parv rf, bind_ctx F mr gr hk (S n) G mask parv nil rf = nil.
Proof. go. Qed.
Lemma bind_ctx_S_ass_nil : forall F mr gr hk n G mask parv na cx, bind_ctx F mr gr hk (S n) G mask parv ((na, None) :: cx) nil = nil.
Proof. go. Qed.
Lemma apply_nil : forall F mr gr hk n G v, apply F mr gr hk n G v nil = v.
Proof. intros; destruct n; reflexivity. Qed.
Lemma apply_0 : forall F mr gr hk G v a args, apply F mr gr hk 0 G v (a :: args) = Tbot.
Proof. go. Qed.
Lemma grab_0 : forall F mr gr hk G fn t rho all skip, grab F mr gr hk 0 G fn t rho all skip = Tbot.
Proof. go. Qed.
Lemma bind_nest_0 : forall F mr gr hk G fn t env rest all skip, bind_nest F mr gr hk 0 G fn t env rest all skip = Tbot.
Proof. go. Qed.
Lemma enter_fix_0 : forall F mr gr hk G fn mfix rho i all skip, enter_fix F mr gr hk 0 G fn mfix rho i all skip = Tbot.
Proof. go. Qed.
Lemma grabrec_0 : forall F mr gr hk G fn d rho all, grabrec F mr gr hk 0 G fn d rho all = Tbot.
Proof. go. Qed.
Lemma evargs_S : forall F mr gr hk n G a l env, evargs F mr gr hk (S n) G (a :: l) env =
  if is_bot (eval F mr gr hk n G a env []) then None
  else match evargs F mr gr hk n G l env with Some vs => Some (eval F mr gr hk n G a env [] :: vs) | None => None end.
Proof. go. Qed.
Lemma evfields_S : forall F mr gr hk n G t k env acc, evfields F mr gr hk (S n) G t (S k) env acc =
  match t with
  | Iapp f a => if is_bot (eval F mr gr hk n G a env []) then None else evfields F mr gr hk n G f k env (eval F mr gr hk n G a env [] :: acc)
  | _ => None
  end.
Proof. go. Qed.
Lemma mkthunks_S : forall F mr gr hk n G p ps e, mkthunks F mr gr hk (S n) G (p :: ps) e = mkthunk F mr gr hk n G p e :: mkthunks F mr gr hk n G ps e.
Proof. go. Qed.
Lemma bind_ctx_S_let : forall F mr gr hk n G mask parv na bd cx rf, bind_ctx F mr gr hk (S n) G mask parv ((na, Some bd) :: cx) rf =
  (if hd false mask then mkthunk F mr gr hk n G bd (bind_ctx F mr gr hk n G (tl mask) parv cx rf ++ List.rev parv)
   else botthunk bd (bind_ctx F mr gr hk n G (tl mask) parv cx rf ++ List.rev parv)) :: bind_ctx F mr gr hk n G (tl mask) parv cx rf.
Proof. go. Qed.
Lemma bind_ctx_S_ass : forall F mr gr hk n G mask parv na cx a rf, bind_ctx F mr gr hk (S n) G mask parv ((na, None) :: cx) (a :: rf) =
  a :: bind_ctx F mr gr hk n G (tl mask) parv cx rf.
Proof. go. Qed.
Lemma apply_S : forall F mr gr hk n G v a args, apply F mr gr hk (S n) G v (a :: args) =
  match v with
  | Tthunk _ th => apply F mr gr hk n G (Thunk.force th) (a :: args)
  | Tclos t rho => grab F mr gr hk n G v t rho (a :: args) false
  | Tfix mfix rho i => enter_fix F mr gr hk n G v mfix rho i (a :: args) false
  | Tpap f pargs skip =>
      match f with
      | Tclos t rho => if skip then eval F mr gr hk n G (tnest_body t) rho (pargs ++ a :: args)
                       else grab F mr gr hk n G f t rho (pargs ++ a :: args) false
      | Tfix mfix rho i => enter_fix F mr gr hk n G f mfix rho i (pargs ++ a :: args) skip
      | _ => Tbot
      end
  | Tblock r np bt prho fs => Taccu (TActor r) (mkthunks F mr gr hk n G (tblock_pars np bt) prho ++ fs ++ a :: args)
  | Tprod _ _ _ => Taccu (TAapp v) (a :: args)
  | Taccu a0 old =>
      match quot_pos gr a0 with
      | Some p =>
          match nth_error (old ++ a :: args) p, nth_error (old ++ a :: args) 3 with
          | Some node, Some fn =>
              match hk_whnf hk n G node with
              | Some w =>
                  match quot_mk_arg gr w with
                  | Some m3 => apply F mr gr hk n G fn (m3 :: skipn (S p) (old ++ a :: args))
                  | None => Taccu a0 (old ++ a :: args)
                  end
              | None => Tbot
              end
          | _, _ => Taccu a0 (old ++ a :: args)
          end
      | None => Taccu a0 (old ++ a :: args)
      end
  | Tbot => Tbot
  end.
Proof. go. Qed.
Lemma grab_S : forall F mr gr hk n G fn t rho all skip, grab F mr gr hk (S n) G fn t rho all skip =
  match t with
  | Ilam _ _ _ => if f_beta F then bind_nest F mr gr hk n G fn t rho all all skip else Taccu (TAclos fn) all
  | _ => eval F mr gr hk n G t rho all
  end.
Proof. go. Qed.
Lemma bind_nest_S : forall F mr gr hk n G fn t env rest all skip, bind_nest F mr gr hk (S n) G fn t env rest all skip =
  match t with
  | Ilam _ _ b =>
      match rest with
      | a :: rest' => bind_nest F mr gr hk n G fn b (a :: env) rest' all skip
      | nil => Tpap fn all skip
      end
  | _ => eval F mr gr hk n G t env rest
  end.
Proof. go. Qed.
Lemma enter_fix_S : forall F mr gr hk n G fn mfix rho i all skip, enter_fix F mr gr hk (S n) G fn mfix rho i all skip =
  match nth_error mfix i with
  | None => Tbot
  | Some d =>
      if skip then grab F mr gr hk n G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true
      else
        if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) then
          match nth_error all (fd_rarg d) with
          | Some (Tthunk _ th) =>
              if is_bot (Thunk.force th) then Tbot
              else grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) (treplace (fd_rarg d) (Thunk.force th) all)
          | Some _ => grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) all
          | None => Tbot
          end
        else grabrec F mr gr hk n G fn d (tfix_env_from mfix rho (length mfix)) all
  end.
Proof. go. Qed.
Lemma grabrec_S : forall F mr gr hk n G fn d rho all, grabrec F mr gr hk (S n) G fn d rho all =
  if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) &&
     match nth_error all (fd_rarg d) with Some a => tis_ctor a | None => false end then
    if f_beta F || Nat.eqb (tnest_arity (fd_body d)) 0 then grab F mr gr hk n G fn (fd_body d) rho all true
    else Taccu (TAclos (Tclos (fd_body d) rho)) all
  else if Nat.leb (length all) (fd_rarg d) then Tpap fn all false
  else
    match nth_error all (fd_rarg d) with
    | Some recarg => Taccu (TAfix recarg (Tpap fn (firstn (fd_rarg d) all) true)) (skipn (S (fd_rarg d)) all)
    | None => Tbot
    end.
Proof. go. Qed.
Lemma eval_case_S : forall F mr gr hk n G ci pars pr c brs env args,
  eval F mr gr hk (S n) G (Icase ci pars pr c brs) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  match iota_br F mr ci brs (force_val (eval F mr gr hk n G c env [])) with
  | Some (ctx, b) =>
      if has_let ctx then
        eval F mr gr hk n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx
                           (List.rev (case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env [])))) ++ env) args
      else eval F mr gr hk n G b (List.rev_append (case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env []))) env) args
  | None =>
      match sing_fires F gr ci brs with
      | Some (nidx, b) =>
          match nidx with
          | O => eval F mr gr hk n G b env args
          | S _ =>
              match hk_guard hk n G ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env with
              | Some true => eval F mr gr hk n G b env args
              | Some false => apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
              | None => Tbot
              end
          end
      | None => apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
      end
  end.
Proof. go. Qed.
Lemma eval_proj_S : forall F mr gr hk n G p c env args,
  eval F mr gr hk (S n) G (Iproj p c) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  if proj_fires F mr p (force_val (eval F mr gr hk n G c env [])) then
    match force_val (eval F mr gr hk n G c env []) with
    | Tblock _ np bt prho fs =>
        if Nat.ltb (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) np then
          match nth_error (tblock_pars np bt) (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
          | Some q => apply F mr gr hk n G (mkthunk F mr gr hk n G q prho) args
          | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
        else
          match nth_error fs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p - np) with
          | Some a => apply F mr gr hk n G a args
          | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
    | Taccu _ cargs =>
        match nth_error cargs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
        | Some a => apply F mr gr hk n G a args
        | None => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
        end
    | _ => apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
    end
  else apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args.
Proof. go. Qed.
Lemma eval_app_S : forall F mr gr hk n G f a env args,
  eval F mr gr hk (S n) G (Iapp f a) env args =
  match ctor_head f with
  | Some r =>
      if Nat.eqb (spine_len (Iapp f a)) (mr_npars mr r + mr_arity mr r) then
        match evfields F mr gr hk n G (Iapp f a) (mr_arity mr r) env nil with
        | Some fs => apply F mr gr hk n G (Tblock r (mr_npars mr r) (Iapp f a)
                                       (tblock_env (Iapp f a) (mr_arity mr r) env) fs) args
        | None => Tbot
        end
      else
        match evargs F mr gr hk n G (snd (spine (Iapp f a))) env with
        | Some vs => eval F mr gr hk n G (Ictor r) env (vs ++ args)
        | None => Tbot
        end
  | None =>
      if is_bot (eval F mr gr hk n G a env nil) then Tbot else eval F mr gr hk n G f env (eval F mr gr hk n G a env nil :: args)
  end.
Proof. intros; unf; push. destruct (ctor_head f) as [r|]; push; [rewrite spine_len_is_spec|]; repeat (first [reflexivity | dcase]; push). Qed.
Lemma eval_rel_S : forall F mr gr hk n G i env args, eval F mr gr hk (S n) G (Irel i) env args =
  match inth i env with Some v => apply F mr gr hk n G v args | None => Tbot end.
Proof. go. Qed.
Lemma eval_atom_S : forall F mr gr hk n G g env args, eval F mr gr hk (S n) G (Iatom g) env args =
  match gget G g with Some v => apply F mr gr hk n G v args | None => if f_delta F g then Tbot else apply F mr gr hk n G (Taccu (TAid g) nil) args end.
Proof. go. Qed.
Lemma eval_prod_S : forall F mr gr hk n G na A B env args, eval F mr gr hk (S n) G (Iprod na A B) env args =
  if is_bot (eval F mr gr hk n G A env nil) then Tbot
  else apply F mr gr hk n G (Tprod na (eval F mr gr hk n G A env nil) (Tclos (Ilam na A B) env)) args.
Proof. go. Qed.
Lemma eval_lam_S : forall F mr gr hk n G na A b env args, eval F mr gr hk (S n) G (Ilam na A b) env args =
  apply F mr gr hk n G (Tclos (Ilam na A b) env) args.
Proof. go. Qed.
Lemma eval_let_S : forall F mr gr hk n G na d A b env args, eval F mr gr hk (S n) G (Ilet na d A b) env args =
  if f_zeta F then
    if is_bot (eval F mr gr hk n G d env nil) then Tbot else eval F mr gr hk n G b (eval F mr gr hk n G d env nil :: env) args
  else apply F mr gr hk n G (Taccu (TAlet na d A b env) nil) args.
Proof. go. Qed.
Lemma eval_ctor_S : forall F mr gr hk n G r env args, eval F mr gr hk (S n) G (Ictor r) env args =
  if Nat.eqb (mr_npars mr r + mr_arity mr r) 0 then apply F mr gr hk n G (Tblock r 0 (Ictor r) nil nil) args
  else apply F mr gr hk n G (Taccu (TActor r) nil) args.
Proof. go. Qed.
Lemma eval_fix_S : forall F mr gr hk n G mfix i env args, eval F mr gr hk (S n) G (Ifix mfix i) env args =
  apply F mr gr hk n G (Tfix mfix env i) args.
Proof. go. Qed.
Lemma eval_thunk_S : forall F mr gr hk n G p env args, eval F mr gr hk (S n) G (Ithunk p) env args =
  apply F mr gr hk n G (mkthunk F mr gr hk n G p env) args.
Proof. go. Qed.
Lemma eval_force_S : forall F mr gr hk n G p env args, eval F mr gr hk (S n) G (Iforce p) env args =
  apply F mr gr hk n G (force_val (eval F mr gr hk n G p env nil)) args.
Proof. go. Qed.

Lemma geval_def : forall F mr gr hk n G gcode g, run F mr gr hk n (Egeval G gcode g) = eval F mr gr hk (pred n) G (gcode g) nil nil.
Proof. intros; destruct n; reflexivity. Qed.
End M.
Export M.
#[global] Opaque M.run M.eval M.evargs M.evfields M.mkthunk M.mkthunks M.bind_ctx M.apply
  M.grab M.bind_nest M.enter_fix M.grabrec.

(** The sealed functions under their former qualified names
    ([ILLazyMachine.eval], …). *)
Abbreviation run := M.run.
Abbreviation eval := M.eval.
Abbreviation evargs := M.evargs.
Abbreviation evfields := M.evfields.
Abbreviation mkthunk := M.mkthunk.
Abbreviation mkthunks := M.mkthunks.
Abbreviation bind_ctx := M.bind_ctx.
Abbreviation apply := M.apply.
Abbreviation grab := M.grab.
Abbreviation bind_nest := M.bind_nest.
Abbreviation enter_fix := M.enter_fix.
Abbreviation grabrec := M.grabrec.
Abbreviation case_fields := M.case_fields.

(** The clause lemmas as rewrite databases: [machine0] (fuel [0] and the
    fuel-independent rows), [machineS] (one step at [S n] on a constructor
    head). *)
#[global] Hint Rewrite eval_0 evargs_nil evargs_0 evfields_O evfields_0 mkthunk_0 mkthunks_0 bind_ctx_0
  apply_nil apply_0 grab_0 bind_nest_0 enter_fix_0 grabrec_0 : machine0.
#[global] Hint Rewrite mkthunk_S mkthunks_S_nil mkthunks_S bind_ctx_S_nil bind_ctx_S_ass_nil bind_ctx_S_let bind_ctx_S_ass
  evargs_S evfields_S apply_S grab_S bind_nest_S enter_fix_S grabrec_S eval_case_S eval_proj_S eval_app_S
  eval_rel_S eval_atom_S eval_prod_S eval_lam_S eval_let_S eval_ctor_S eval_fix_S eval_thunk_S eval_force_S : machineS.

(** [machine_step]: every machine function applied at [S n] to its old
    clause text, all at once, with the calls at [n] folded back to the
    eleven functions (the old [simpl] of a mutual-fixpoint step).  For
    proofs that relate all eleven functions by one induction ([gext],
    [none_hk]); a proof about one clause rewrites with its [_S] lemma. *)
Ltac machine_step :=
  rewrite ?eval_def, ?evargs_def, ?evfields_def, ?mkthunk_def, ?mkthunks_def, ?bind_ctx_def,
    ?apply_def, ?grab_def, ?bind_nest_def, ?enter_fix_def, ?grabrec_def;
  rewrite ?run_def;
  cbn [f_depth_ext ev_f interp lsel mev_body rtab is_Mev hk_tab mbot evbot];
  try (unfold mev_case_tail; cbn [interp lsel rtab is_Mev hk_tab mbot evbot]);
  rewrite <- ?run_def; rewrite ?geval_def;
  rewrite <- ?eval_def, <- ?evargs_def, <- ?evfields_def, <- ?mkthunk_def, <- ?mkthunks_def,
    <- ?bind_ctx_def, <- ?apply_def, <- ?grab_def, <- ?bind_nest_def, <- ?enter_fix_def, <- ?grabrec_def.

(** ** 6. The linker: the global slots in dependency order

    A δ slot is a global thunk: its header is the atom [Iatom g] (E2-il2:
    the header holds no code; readback and [tdec] answer [Iatom g] for a
    global thunk whatever its header), its suspension the weak head of the
    slot's code [gcode g], computed (and [gcode g] read) on first force, as
    the kernel's [cClosure.ml] [Table.lookup]/[value_of].  The run is one
    step of the call tree ([Egeval G gcode g]: the tail call of
    [Eeval G (gcode g) [] []], which carries [gcode] and [g], not the
    code), hence its fuel [pred fuel] ([geval_def]). *)

Section Link.
Variable F : flags.
Variable mr : mreadings.
Variable gr : grules.
Variable hk : hooks.

(** The value of [t] in [env], forced. *)
Definition whnf (fuel : nat) (G : gtab) (t : il) (env : list tvalue) : tvalue :=
  force_val (eval F mr gr hk fuel G t env nil).

Definition tlink_slot (gcode : gidx -> il) (fuel : nat) (G : gtab) (g : gidx) : tvalue :=
  if f_delta F g then
    Tthunk (Some g, Iatom g, nil) (Thunk.delay (fun _ => whnf (pred fuel) G (gcode g) nil))
  else Taccu (TAid g) nil.

Definition tlink (gcode : gidx -> il) (ng : nat) (fuel : nat) : gtab :=
  fold_left (fun G g => gset G g (tlink_slot gcode fuel G g)) (gidx_seq ng) PLeaf.
End Link.

(** ** 7. Without readings the hooks are never called

    Under [gr_none] neither T1 nor T2 fires ([sing_fires] and [quot_pos]
    read nothing): every call of the block is the same at any two hooks,
    at every fuel (packet M: the instance the engines run until ARCH-B
    gives the front's [grules] is [gr_none]/[hk_none]). *)

Section None.
Variables (F : flags) (mr : mreadings) (hk hk' : hooks).

Lemma sing_fires_none ci brs : sing_fires F gr_none ci brs = None.
Proof. unfold sing_fires. destruct (f_iota F), (ci_rel_i ci); reflexivity. Qed.

Lemma quot_pos_none a : quot_pos gr_none a = None.
Proof. destruct a; reflexivity. Qed.

Lemma run_none_hk n c : run F mr gr_none hk n c = run F mr gr_none hk' n c.
Proof.
  rewrite !run_def. revert c. induction n as [|n IH]; intros c; [reflexivity|].
  cbn [f_depth_ext]. destruct c;
    cbn [interp lsel ev_f mev_body mev_case_tail rtab is_Mev hk_tab];
    repeat first
      [ progress rewrite ?IH, ?sing_fires_none, ?quot_pos_none
      | progress cbn [interp lsel ev_f mev_body mev_case_tail rtab is_Mev hk_tab]
      | progress unfold mev_case_tail
      | match goal with |- context [match ?x with _ => _ end] => destruct x end ];
    reflexivity.
Qed.

Local Abbreviation HN := (fun n =>
  (forall G t env args, eval F mr gr_none hk n G t env args = eval F mr gr_none hk' n G t env args) /\
  (forall G l env, evargs F mr gr_none hk n G l env = evargs F mr gr_none hk' n G l env) /\
  (forall G t k env acc, evfields F mr gr_none hk n G t k env acc = evfields F mr gr_none hk' n G t k env acc) /\
  (forall G p e, mkthunk F mr gr_none hk n G p e = mkthunk F mr gr_none hk' n G p e) /\
  (forall G ps e, mkthunks F mr gr_none hk n G ps e = mkthunks F mr gr_none hk' n G ps e) /\
  (forall G mask parv cx rf, bind_ctx F mr gr_none hk n G mask parv cx rf = bind_ctx F mr gr_none hk' n G mask parv cx rf) /\
  (forall G v args, apply F mr gr_none hk n G v args = apply F mr gr_none hk' n G v args) /\
  (forall G fn t rho all skip, grab F mr gr_none hk n G fn t rho all skip = grab F mr gr_none hk' n G fn t rho all skip) /\
  (forall G fn t env rest all skip,
     bind_nest F mr gr_none hk n G fn t env rest all skip = bind_nest F mr gr_none hk' n G fn t env rest all skip) /\
  (forall G fn mfix rho i all skip,
     enter_fix F mr gr_none hk n G fn mfix rho i all skip = enter_fix F mr gr_none hk' n G fn mfix rho i all skip) /\
  (forall G fn d rho all, grabrec F mr gr_none hk n G fn d rho all = grabrec F mr gr_none hk' n G fn d rho all)).

Lemma none_hk_all n : HN n.
Proof.
  repeat split; intros;
    rewrite ?eval_def, ?evargs_def, ?evfields_def, ?mkthunk_def, ?mkthunks_def, ?bind_ctx_def,
      ?apply_def, ?grab_def, ?bind_nest_def, ?enter_fix_def, ?grabrec_def;
    match goal with |- run _ _ _ _ _ ?c = _ => exact (run_none_hk n c) end.
Qed.

Lemma eval_none_hk n G t env args : eval F mr gr_none hk n G t env args = eval F mr gr_none hk' n G t env args.
Proof. rewrite !eval_def. exact (run_none_hk n (Eeval G t env args)). Qed.
Lemma apply_none_hk n G v args : apply F mr gr_none hk n G v args = apply F mr gr_none hk' n G v args.
Proof. rewrite !apply_def. exact (run_none_hk n (Eapply G v args)). Qed.
Lemma mkthunk_none_hk n G p e : mkthunk F mr gr_none hk n G p e = mkthunk F mr gr_none hk' n G p e.
Proof. rewrite !mkthunk_def. exact (run_none_hk n (Emkthunk G p e)). Qed.
Lemma whnf_none_hk n G t env : whnf F mr gr_none hk n G t env = whnf F mr gr_none hk' n G t env.
Proof. unfold whnf. rewrite eval_none_hk. reflexivity. Qed.

Lemma tlink_none_hk gcode ng N : tlink F mr gr_none hk gcode ng N = tlink F mr gr_none hk' gcode ng N.
Proof.
  unfold tlink. generalize (PLeaf : gtab). induction (gidx_seq ng) as [|g gs IH]; intros G; [reflexivity|].
  cbn [fold_left]. rewrite <- IH. unfold tlink_slot. destruct (f_delta F g); [|reflexivity].
  rewrite whnf_none_hk. reflexivity.
Qed.

End None.
