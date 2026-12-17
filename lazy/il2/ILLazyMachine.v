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
      lookups). *)

From Stdlib Require Import List Arith PArith.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk.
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

(** ** 4. The evaluator *)

Section Eval.
Variable F : flags.
Variable mr : mreadings.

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

(** [eval fuel G t env args]: [OPeval t] in [env], its value applied to
    [args] ([Tbot]: fuel, or an ill-scoped index).  [apply fuel G v
    args]: the value [v] entered with the arguments [args] (the rows of
    [APPLY]/[RESTART]/[GRAB]/[GRABREC]/[ACCUMULATE]; no arguments: [v]
    itself, unforced, as [OPaccess]/[GETGLOBAL] leave it).  The helpers
    are functions of the mutual block (not local closures) so that the
    extracted evaluator allocates no closure per step, and no row's
    alternative is bound by a [let] (extracted OCaml would compute it
    eagerly); a [let] binds only a value every branch needs (the
    scrutinee), tested by [is_bot] (C47). *)
Fixpoint eval (fuel : nat) (G : gtab) (t : il) (env : list tvalue) (args : list tvalue) {struct fuel}
  : tvalue :=
  match fuel with
  | O => Tbot
  | S n =>
    match t with
    | Irel i => match inth i env with Some v => apply n G v args | None => Tbot end
    | Iatom g => match gget G g with Some v => apply n G v args | None => Tbot end
    | Iprod na A B =>
        (* C1: the codomain closure, the domain's value, [OPmakeprod] *)
        let vA := eval n G A env nil in
        if is_bot vA then Tbot else apply n G (Tprod na vA (Tclos (Ilam na A B) env)) args
    | Ilam _ _ _ => apply n G (Tclos t env) args
    | Ilet na d A b =>
        if f_zeta F then
          let vd := eval n G d env nil in
          if is_bot vd then Tbot else eval n G b (vd :: env) args
        else apply n G (Taccu (TAlet na d A b env) nil) args
    | Iapp f a =>
        match ctor_head f with
        | Some r =>
            (* a constructor spine: a block iff exactly [npars + arity]
               arguments (§4.1's reading, [ILMachine.expand]) *)
            let sh := mr_shape mr r in
            let np := fst sh in
            let ar := snd sh in
            if spine_len_is t np ar then
              (* the parameters stay ghost code, the fields are run; the
                 block keeps its environment only for open parameters *)
              match evfields n G t ar env nil with
              | Some fs =>
                  apply n G (Tblock r np t (tblock_env t ar env) fs) args
              | None => Tbot
              end
            else
              match evargs n G (snd (spine t)) env with
              | Some vs => eval n G (Ictor r) env (vs ++ args)
              | None => Tbot
              end
        | None =>
            (* any other head: the argument's value on the stack, the
               function part next (the spine's arguments right to left, as
               [args_code] runs them) *)
            let va := eval n G a env nil in
            if is_bot va then Tbot else eval n G f env (va :: args)
        end
    | Ictor r =>
        if (let sh := mr_shape mr r in Nat.eqb (fst sh + snd sh) 0) then apply n G (Tblock r 0 t nil nil) args
        else apply n G (Taccu (TActor r) nil) args
    | Icase ci pars pr c brs =>
        let sc := force_val (eval n G c env nil) in
        if is_bot sc then Tbot else
        match iota_br ci brs sc with
        | Some (ctx, b) =>
            (* the branch prologue ([OPbindfields]): the fields after the
               parameters, last first, onto the environment; the let
               binders' thunks over the parameters' *)
            let npar := ci_npar_i ci in
            let fields :=
              match sc with
              | Tblock _ np bt prho fs =>
                  if Nat.leb np npar then skipn (npar - np) fs
                  else mkthunks n G (skipn npar (tblock_pars np bt)) prho ++ fs
              | Taccu _ cargs => skipn npar cargs
              | _ => nil
              end in
            if has_let ctx then
              eval n G b (bind_ctx n G (mkthunks n G pars env) ctx (List.rev fields) ++ env) args
            else eval n G b (List.rev_append fields env) args
        | None => apply n G (Taccu (TAswitch ci pars pr sc brs env) nil) args
        end
    | Iproj p c =>
        let sc := force_val (eval n G c env nil) in
        if is_bot sc then Tbot else
        if proj_fires p sc then
          let i := pr_npars trd p + pr_arg trd p in
          match sc with
          | Tblock _ np bt prho fs =>
              if Nat.ltb i np then
                match nth_error (tblock_pars np bt) i with
                | Some q => apply n G (mkthunk n G q prho) args
                | None => apply n G (Taccu (TAproj p sc) nil) args
                end
              else
                match nth_error fs (i - np) with
                | Some a => apply n G a args
                | None => apply n G (Taccu (TAproj p sc) nil) args
                end
          | Taccu _ cargs =>
              match nth_error cargs i with
              | Some a => apply n G a args
              | None => apply n G (Taccu (TAproj p sc) nil) args
              end
          | _ => apply n G (Taccu (TAproj p sc) nil) args
          end
        else apply n G (Taccu (TAproj p sc) nil) args
    | Ifix mfix i => apply n G (Tfix mfix env i) args
    | Ithunk p => apply n G (mkthunk n G p env) args
    | Iforce p => apply n G (force_val (eval n G p env nil)) args
    end
  end

(** the arguments' values (not forced), first first *)
with evargs (fuel : nat) (G : gtab) (l : list il) (env : list tvalue) {struct fuel} : option (list tvalue) :=
  match l with
  | nil => Some nil
  | a :: l' =>
      match fuel with
      | O => None
      | S n =>
          let v := eval n G a env nil in
          if is_bot v then None
          else match evargs n G l' env with Some vs => Some (v :: vs) | None => None end
      end
  end

(** the values of the last [k] arguments of the spine [t], first first,
    onto [acc] (a block's fields, no spine list built) *)
with evfields (fuel : nat) (G : gtab) (t : il) (k : nat) (env : list tvalue) (acc : list tvalue) {struct fuel}
  : option (list tvalue) :=
  match k with
  | O => Some acc
  | S k' =>
      match fuel, t with
      | S n, Iapp f a =>
          let v := eval n G a env nil in
          if is_bot v then None else evfields n G f k' env (v :: acc)
      | _, _ => None
      end
  end

(** [OPlazy]: a suspension of the payload's forced value *)
with mkthunk (fuel : nat) (G : gtab) (p : il) (e : list tvalue) {struct fuel} : tvalue :=
  match fuel with
  | O => botthunk p e
  | S n => Tthunk (None, p, e) (Thunk.delay (fun _ => force_val (eval n G p e nil)))
  end

(** C45: one thunk per payload whatever the fuel (bot-thunks once it is
    out), so the list has the length the code expects *)
with mkthunks (fuel : nat) (G : gtab) (ps : list il) (e : list tvalue) {struct fuel} : list tvalue :=
  match fuel with
  | O => botthunks ps e
  | S n => match ps with nil => nil | p :: ps' => mkthunk n G p e :: mkthunks n G ps' e end
  end

(** a branch's context ([ILMachine.bind_ctx]): an assumption takes the
    next field, a let binder a thunk of its body over the context so far
    and the parameters; C45: at fuel [0] the same shape with bot-thunks *)
with bind_ctx (fuel : nat) (G : gtab) (parv : list tvalue) (cx : list (aname * option il)) (rf : list tvalue)
    {struct fuel} : list tvalue :=
  match fuel with
  | O => bind_ctx_bot parv cx rf
  | S n =>
      match cx with
      | nil => nil
      | (_, Some bd) :: cx' => let s := bind_ctx n G parv cx' rf in mkthunk n G bd (s ++ List.rev parv) :: s
      | (_, None) :: cx' => match rf with a :: rf' => a :: bind_ctx n G parv cx' rf' | nil => nil end
      end
  end

with apply (fuel : nat) (G : gtab) (v : tvalue) (args : list tvalue) {struct fuel} : tvalue :=
  match args with
  | nil => v
  | _ :: _ =>
  match fuel with
  | O => Tbot
  | S n =>
    match v with
    | Tthunk _ th => apply n G (Thunk.force th) args
    | Tclos t rho => grab n G v t rho args false
    | Tfix mfix rho i => enter_fix n G v mfix rho i args false
    | Tpap f pargs skip =>
        (* [RESTART]: the pap's arguments below the new ones *)
        match f with
        | Tclos t rho => if skip then eval n G (tnest_body t) rho (pargs ++ args) else grab n G f t rho (pargs ++ args) false
        | Tfix mfix rho i => enter_fix n G f mfix rho i (pargs ++ args) skip
        | _ => Tbot
        end
    | Tblock r np bt prho fs =>
        (* a block applied: an [Actor] of all its arguments *)
        Taccu (TActor r) (mkthunks n G (tblock_pars np bt) prho ++ fs ++ args)
    | Tprod _ _ _ => Taccu (TAapp v) args
    | Taccu a old => Taccu a (old ++ args)
    | Tbot => Tbot
    end
  end
  end

(** [GRAB (tnest_arity t)] with the function register [fn]: the λ-nest
    [t] entered with the arguments [all], one binder per argument
    ([bind_nest]); too few arguments: a pap; β off: an [Aclos] *)
with grab (fuel : nat) (G : gtab) (fn : tvalue) (t : il) (rho : list tvalue) (all : list tvalue) (skip : bool)
    {struct fuel} : tvalue :=
  match fuel with
  | O => Tbot
  | S n =>
      match t with
      | Ilam _ _ _ => if f_beta F then bind_nest n G fn t rho all all skip else Taccu (TAclos fn) all
      | _ => eval n G t rho all
      end
  end

(** the binders of the nest [t] bound to the arguments [rest] one at a
    time onto [env] (the nest and the stack walked together, [GRAB]'s
    environment [rev_firstn] built on the way); [all]: the whole stack,
    for the pap *)
with bind_nest (fuel : nat) (G : gtab) (fn : tvalue) (t : il) (env : list tvalue) (rest : list tvalue)
    (all : list tvalue) (skip : bool) {struct fuel} : tvalue :=
  match fuel with
  | O => Tbot
  | S n =>
      match t with
      | Ilam _ _ b =>
          match rest with
          | a :: rest' => bind_nest n G fn b (a :: env) rest' all skip
          | nil => Tpap fn all skip
          end
      | _ => eval n G t env rest
      end
  end

(** entering a fixpoint component ([GRABREC r], the recursive argument
    forced first with fix on; [skip]: a skip pap's [RESTART]).  FixRel
    (lazy port, WP-A2a): a component whose recursive argument is
    irrelevant ([fd_rel_ok d = false], [ILRed.fd_rel_ok]) is entered as
    with fix off: the recursive argument is not forced, and [grabrec]
    returns the pap (too few arguments) or the [TAfix] accumulator. *)
with enter_fix (fuel : nat) (G : gtab) (fn : tvalue) (mfix : list (aname * il * nat * il)) (rho : list tvalue)
    (i : nat) (all : list tvalue) (skip : bool) {struct fuel} : tvalue :=
  match fuel with
  | O => Tbot
  | S n =>
  match nth_error mfix i with
  | None => Tbot
  | Some d =>
      if skip then grab n G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true
      else
        let r := fd_rarg d in
        if f_fix F && fd_rel_ok d && Nat.ltb r (length all) then
          match nth_error all r with
          | Some (Tthunk _ th) =>
              (* the forced value replaces the thunk on the stack *)
              let w := Thunk.force th in
              if is_bot w then Tbot else grabrec n G fn d (tfix_env_from mfix rho (length mfix)) (treplace r w all)
          | Some _ => grabrec n G fn d (tfix_env_from mfix rho (length mfix)) all
          | None => Tbot
          end
        else grabrec n G fn d (tfix_env_from mfix rho (length mfix)) all
  end
  end

with grabrec (fuel : nat) (G : gtab) (fn : tvalue) (d : aname * il * nat * il) (rho : list tvalue)
    (all : list tvalue) {struct fuel} : tvalue :=
  match fuel with
  | O => Tbot
  | S n =>
  let r := fd_rarg d in
  let t := fd_body d in
  if f_fix F && fd_rel_ok d && Nat.ltb r (length all) &&
     match nth_error all r with Some a => tis_ctor a | None => false end then
    if f_beta F || Nat.eqb (tnest_arity t) 0 then grab n G fn t rho all true
    else Taccu (TAclos (Tclos t rho)) all
  else if Nat.leb (length all) r then Tpap fn all false
  else
    match nth_error all r with
    | Some recarg => Taccu (TAfix recarg (Tpap fn (firstn r all) true)) (skipn (S r) all)
    | None => Tbot
    end
  end.

(** The value of [t] in [env], forced. *)
Definition whnf (fuel : nat) (G : gtab) (t : il) (env : list tvalue) : tvalue :=
  force_val (eval fuel G t env nil).

(** ** 5. The linker: the global slots in dependency order *)

Definition tlink_slot (gcode : gidx -> il) (fuel : nat) (G : gtab) (g : gidx) : tvalue :=
  if f_delta F g then
    Tthunk (Some g, gcode g, nil) (Thunk.delay (fun _ => whnf fuel G (gcode g) nil))
  else Taccu (TAid g) nil.

Definition tlink (gcode : gidx -> il) (ng : nat) (fuel : nat) : gtab :=
  fold_left (fun G g => gset G g (tlink_slot gcode fuel G g)) (gidx_seq ng) PLeaf.

End Eval.
