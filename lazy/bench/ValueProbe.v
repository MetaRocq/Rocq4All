(** PROBE (lazy-value plan, 2026-10-20) — feasibility of the value-level
    driver on il2's tree values, run inside Rocq by [vm_compute].
    Throwaway; nothing here is a theorem of the development except the
    one lemma [vzip_vspine].  Results are recorded in VALUE_PLAN.md §P.

    P1  a kernel-style head view ([vspine]: the accumulator nest flattened
        to a head and a stack) and its inverse ([vzip]), with the lemma
        [vzip_vspine] — the shape [VALUE_ENGINE.view]/[plug] need.
    P2  a δ-OFF run of the existing machine (flags with [f_delta] masked,
        the kernel's `betaiotazeta` whnf) and a 20-line [unfold1] (one δ
        step at the blocking position under the frames, then weak head)
        — the kernel's lazy δ, on il2's values without readback.
    P3  η on values: a λ-closure applied to a fresh level atom
        ([Taccu (TAid level) []]) evaluates its body under the variable.
    P4  timing: a 30-line value-level comparator of constructor values
        (force, compare blocks, recurse on fields — the kernel's
        [convert_stacks] on [FConstruct]) against the current driver
        ([template_compare]) and the term-level engine driver
        ([engine_compare LazyEngine.reduce], M1's "elazy") on B2's rows,
        all by [vm_compute] in this file (apples to apples: same
        evaluator, same unary fuel). *)
From Stdlib Require Import List Arith PArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine ILLazyInv.
From MetaRocq.Lazy Require Import LazyFront LazyEngine.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionEngine.
From MetaRocq.LazyBench Require Import BenchProblems ProbeRows.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.

(** ** P1. The head view and its inverse *)

Inductive pframe : Type :=
| PFapp (args : list tvalue)
| PFcase (ci : cinfo) (pars : list il) (pr : il) (brs : list (list (aname * option il) * il)) (env : list tvalue)
| PFproj (p : nat)
| PFfix (fp : tvalue).

(** The kernel's [(head, stack)]: innermost frame first. *)
Fixpoint vspine (v : tvalue) (acc : list pframe) : tvalue * list pframe :=
  match v with
  | Taccu (TAswitch ci pars pr sc brs env) args => vspine sc (PFcase ci pars pr brs env :: PFapp args :: acc)
  | Taccu (TAproj p sc) args => vspine sc (PFproj p :: PFapp args :: acc)
  | Taccu (TAfix r fp) args => vspine r (PFfix fp :: PFapp args :: acc)
  | Taccu a args => (Taccu a [], PFapp args :: acc)
  | _ => (v, acc)
  end.

Definition vapp (h : tvalue) (args : list tvalue) : tvalue :=
  match h with
  | Taccu a old => Taccu a (old ++ args)
  | _ => match args with [] => h | _ => Tpap h args false end
  end.

(** The kernel's [zip]. *)
Fixpoint vzip (h : tvalue) (K : list pframe) : tvalue :=
  match K with
  | [] => h
  | PFapp args :: K => vzip (vapp h args) K
  | PFcase ci pars pr brs env :: K => vzip (Taccu (TAswitch ci pars pr h brs env) []) K
  | PFproj p :: K => vzip (Taccu (TAproj p h) []) K
  | PFfix fp :: K => vzip (Taccu (TAfix h fp) []) K
  end.

Lemma vzip_vspine : forall v acc, vzip (fst (vspine v acc)) (snd (vspine v acc)) = vzip v acc.
Proof.
  fix IH 1. intros v acc.
  destruct v; try reflexivity.
  destruct t; try reflexivity; cbn.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
Qed.

(** ** P2. δ off, and one δ step at the blocking position *)

(* depth fuel: a suspension inherits the fuel of its creation, so a numeral of n layers needs more than n; fact8 has 40320 *)
Definition probe_fuel : nat := 100000.

Definition probe_prog (Σ : E.global_declarations) (Γ : E.context) (t : T.term) : option lazy_prog :=
  lazy_front probe_fuel Σ Γ t.

Definition nodelta (F : flags) : flags :=
  mkflags (f_beta F) (f_zeta F) (f_iota F) (f_fix F) (fun _ => false) (f_proj F).

(** The table at δ off: every slot an accumulator [Taccu (TAid g) []]. *)
Definition link0 (P : lazy_prog) : gtab :=
  tlink (nodelta (lp_F P)) (lp_mr P) gr_none hk_none (lp_gcode P) (lp_ng P) probe_fuel.

(** The δ-off value of an atom's body (the kernel's [Table.lookup] at
    `betaiotazeta`; il2's goal-C "G_δ" slot). *)
Definition slot (P : lazy_prog) (G0 : gtab) (g : nat) : tvalue :=
  whnf (nodelta (lp_F P)) (lp_mr P) gr_none hk_none probe_fuel G0 (lp_gcode P g) [].

(** [unfold1]: the kernel's `unfold_ref_with_args` + `whd_stack`: the
    blocking atom (a constant with a body) at the bottom of the spine is
    replaced by its slot's value, and the frames above it are re-run
    (prototype il2proto.ml:970-1006, `unfold`). *)
Fixpoint unfold1 (P : lazy_prog) (G0 : gtab) (fuel : nat) (v : tvalue) {struct fuel} : option tvalue :=
  match fuel with
  | 0 => None
  | S n =>
    let F0 := nodelta (lp_F P) in let mr := lp_mr P in
    match v with
    | Taccu (TAid g) args =>
        if f_delta (lp_F P) g then Some (force_val (apply F0 mr gr_none hk_none probe_fuel G0 (slot P G0 g) args)) else None
    | Taccu (TAswitch ci pars pr sc brs env) args =>
        match unfold1 P G0 n sc with
        | Some sc' => Some (force_val (eval F0 mr gr_none hk_none probe_fuel G0 (Icase ci pars pr (Irel (length env)) brs) (env ++ [sc']) args))
        | None => None
        end
    | Taccu (TAproj p sc) args =>
        match unfold1 P G0 n sc with
        | Some sc' => Some (force_val (eval F0 mr gr_none hk_none probe_fuel G0 (Iproj p (Irel 0)) [sc'] args))
        | None => None
        end
    | Taccu (TAfix r (Tpap fn pre true)) args =>
        match unfold1 P G0 n r with
        | Some r' => Some (force_val (apply F0 mr gr_none hk_none probe_fuel G0 fn (pre ++ r' :: args)))
        | None => None
        end
    | _ => None
    end
  end.

Definition head_atom (v : tvalue) : option nat :=
  match v with Taccu (TAid g) _ => Some g | _ => None end.

(** mul30 at δ off: [Nat.mul 30 30] is the atom [mul] applied to two
    blocks; one δ step enters the fixpoint (the argument is a
    constructor) and stops at [Nat.add]'s atom; a second gives [S _]. *)
Definition P_mul30 : option lazy_prog := probe_prog (pb_env row_mul30) [] (pb_left row_mul30).

Definition p2_shapes : option (option nat * option nat * bool * bool) :=
  match P_mul30 with
  | None => None
  | Some P =>
    let G0 := link0 P in
    let v0 := whnf (nodelta (lp_F P)) (lp_mr P) gr_none hk_none probe_fuel G0 (lp_code P) [] in
    match unfold1 P G0 10 v0 with
    | Some v1 =>
      match unfold1 P G0 10 v1 with
      | Some v2 => Some (head_atom v0, head_atom v1, tis_ctor v2, negb (tis_ctor v1))
      | None => None
      end
    | None => None
    end
  end.

(** Both heads are atoms (different ones), the second step gives a
    constructor: the kernel's lazy δ on il2 values, no readback. *)
Example p2_ok : match p2_shapes with
  | Some (Some g0, Some g1, true, true) => negb (Nat.eqb g0 g1) = true
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.

(** ** P3. η: a closure applied to a fresh level *)

(** Levels are atoms at or above the table's size (no code mentions
    them, no body: [f_delta] is false there). *)
Definition level (P : lazy_prog) (l : nat) : tvalue := Taccu (TAid (lp_ng P + l)) [].

Definition P_eta : option lazy_prog := probe_prog (env_eta.1).(E.declarations) [] l_eta.

(** The closure [fun x => x + 0] applied to the level: at δ on, [Nat.add]
    unfolds and its fixpoint is stuck on the level ([TAfix] frame on the
    level's head); the view reads the level back as the head. *)
Definition p3_shape : option (bool * bool * nat) :=
  match P_eta with
  | None => None
  | Some P =>
    let F := lp_F P in let mr := lp_mr P in
    let G := tlink F mr gr_none hk_none (lp_gcode P) (lp_ng P) probe_fuel in
    let clos := whnf F mr gr_none hk_none probe_fuel G (lp_code P) [] in
    let body := force_val (apply F mr gr_none hk_none probe_fuel G clos [level P 0]) in
    let '(h, K) := vspine body [] in
    Some (match clos with Tclos _ _ => true | _ => false end,
          match head_atom h with Some g => Nat.eqb g (lp_ng P) | None => false end, length K)
  end.

(* frames: the level's own (empty) argument frame, the [Zfix] frame of [Nat.add] stuck on it, the [Zapp [0]] frame *)
Example p3_ok : p3_shape = Some (true, true, 3).
Proof. vm_compute. reflexivity. Qed.

(** ** P4. Timing: a value-level comparator against the two term drivers *)

Definition universes := template_exact_universes.
Definition old_fuel : nat := 65536.

Definition run_old (p : problem) : option bool :=
  template_compare (pb_env p) universes old_fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition run_elazy (p : problem) : option bool :=
  engine_compare LazyEngine.reduce (pb_env p) universes old_fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).

(** The two sides loaded ONCE as the arguments of a hypothesis (an atom
    without a body): the program's goal is [h l r]; its weak head is the
    accumulator [h [vl; vr]] whose arguments are the two values. *)
Definition nat_ind : inductive := {| inductive_mind := (MPfile ["Datatypes"%bs; "Init"%bs; "Corelib"%bs], "nat"%bs); inductive_ind := 0 |}.
Definition hyp_ctx : E.context :=
  [{| decl_name := {| binder_name := nAnon; binder_relevance := Relevant |};
      decl_body := None; decl_type := T.tInd nat_ind [] |}].
Definition pair_goal (p : problem) : T.term := T.tApp (T.tRel 0) [pb_left p; pb_right p].
Definition vload (p : problem) : option lazy_prog := probe_prog (pb_env p) hyp_ctx (pair_goal p).

Definition ctor_fields (mr : mreadings) (v : tvalue) : list tvalue :=
  match v with
  | Tblock _ _ _ _ fs => fs
  | Taccu (TActor r) args => skipn (mr_npars mr r) args
  | _ => []
  end.

(** Constructor values compared field by field, forcing on the way (the
    kernel's [FConstruct]/[FConstruct] case and [convert_stacks]); false on
    anything else (enough for B2's value rows). *)
Fixpoint vconv_nf (mr : mreadings) (fuel : nat) (v1 v2 : tvalue) {struct fuel} : bool :=
  match fuel with
  | 0 => false
  | S n =>
    let v1 := force_val v1 in let v2 := force_val v2 in
    match tctor_view v1, tctor_view v2 with
    | Some (r1, n1), Some (r2, n2) =>
        Nat.eqb r1 r2 && Nat.eqb n1 n2 && vconvs_nf mr n (ctor_fields mr v1) (ctor_fields mr v2)
    | _, _ => false
    end
  end
with vconvs_nf (mr : mreadings) (fuel : nat) (l1 l2 : list tvalue) {struct fuel} : bool :=
  match fuel with
  | 0 => false
  | S n =>
    match l1, l2 with
    | [], [] => true
    | a :: l1, b :: l2 => vconv_nf mr n a b && vconvs_nf mr n l1 l2
    | _, _ => false
    end
  end.

(** The comparator's fuel counts constructor layers: fact8's value has
    40320 of them. *)
Definition cmp_fuel : nat := 100000.

Definition run_value (p : problem) : option bool :=
  match vload p with
  | None => None
  | Some P =>
    let F := lp_F P in let mr := lp_mr P in
    let G := tlink F mr gr_none hk_none (lp_gcode P) (lp_ng P) probe_fuel in
    match whnf F mr gr_none hk_none probe_fuel G (lp_code P) [] with
    | Taccu _ [vl; vr] => Some (vconv_nf mr cmp_fuel vl vr)
    | _ => None
    end
  end.

(** The load alone (tables, closure, translation), for the split. *)
Definition run_load (p : problem) : option nat :=
  match vload p with Some P => Some (lp_ng P) | None => None end.

(* Verdicts first (and warm-up). *)
Example v_mul30 : run_value row_mul30 = Some true. Proof. vm_compute. reflexivity. Qed.
Example v_mul30_neq : run_value row_mul30_neq = Some false. Proof. vm_compute. reflexivity. Qed.
Example v_add200 : run_value row_add200 = Some true. Proof. vm_compute. reflexivity. Qed.
Example v_map200 : run_value row_map200 = Some true. Proof. vm_compute. reflexivity. Qed.
Example v_rev10 : run_value row_rev10 = Some true. Proof. vm_compute. reflexivity. Qed.
Example v_share_beta : run_value row_share_beta = Some true. Proof. vm_compute. reflexivity. Qed.
Eval vm_compute in run_value row_fact8. (* see §7: the 30-line comparator declines a shape here; the engine driver agrees with the old one *)
Example v_zmul : run_value row_zmul = Some true. Proof. vm_compute. reflexivity. Qed.

(* Times (the compile log carries them: "Finished transaction"). *)
Time Eval vm_compute in run_load row_mul30.
Time Eval vm_compute in run_value row_mul30.
Time Eval vm_compute in run_old row_mul30.
Time Eval vm_compute in run_elazy row_mul30.

Time Eval vm_compute in run_load row_add200.
Time Eval vm_compute in run_value row_add200.
Time Eval vm_compute in run_old row_add200.

Time Eval vm_compute in run_load row_map200.
Time Eval vm_compute in run_value row_map200.
Time Eval vm_compute in run_old row_map200.

Time Eval vm_compute in run_load row_rev10.
Time Eval vm_compute in run_value row_rev10.
Time Eval vm_compute in run_old row_rev10.
Time Eval vm_compute in run_elazy row_rev10.

Time Eval vm_compute in run_load row_share_beta.
Time Eval vm_compute in run_value row_share_beta.
Time Eval vm_compute in run_old row_share_beta.

Time Eval vm_compute in run_load row_zmul.
Time Eval vm_compute in run_value row_zmul.
Time Eval vm_compute in run_old row_zmul.

Time Eval vm_compute in run_load row_fact8.
Time Eval vm_compute in run_value row_fact8.
Time Eval vm_compute in run_old row_fact8.
