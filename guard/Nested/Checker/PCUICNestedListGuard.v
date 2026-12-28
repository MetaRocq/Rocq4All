(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuardSpecification PCUICFixObligation PCUICSigmaCalculus.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.

(** * A decidable guard for recursion through [list] (run 292)

    [list_nested_guard] accepts what the structural guard accepts, and one
    more class of fixpoints, recognised by [nested_listb] on the syntax:

      fix f (x_0 .. x_n : ..) {struct x_n} :=
        match x_n with
        | C y_1 .. y_k => .. (fix g (l : L A) {struct l} :=
                                match l with
                                | nil => e_nil
                                | cons a l' => e_cons
                                end) y_j ..
        end

    - one definition, its recursive argument [x_n] matched at once;
    - in a branch, [f] occurs only inside inner fixpoints applied to a
      field [y_j] of the branch (the applications around them may be
      anything not mentioning [f]);
    - an inner fixpoint has one definition, recursive argument [0], a
      single [λ l] whose body matches [l] on a block [L] of [list] shape
      ([list_shapedb]: one parameter, two constructors of arities 0 and 2);
    - [e_nil] mentions neither [f] nor [g]; in [e_cons], [f] occurs only as
      [f a] and [g] only as [g l'] ([calls_only]).

    The inductive matched by the outer [match] and the list block are read
    from the term and the environment: nothing is fixed to one family or
    one helper constant.  Run 294: an accepted nested fixpoint has, for
    each inner fixpoint, a nil and a cons obligation ([nested_obligations]);
    every other fixpoint has the structural obligations
    [FixShape.fix_obligation_list].  Run 297: in a branch all inner calls
    are the same term, applied to a field declared at the inner domain
    [L]; all inner fixpoints have one codomain [Q]; and the outer step
    [x : T, y : Q ⊢ match x with .. end : P] (calls replaced by [y]) is one
    more obligation ([outer_obligation]). *)

Module NestedListGuard.

(** [t] mentions [f] only as [f a] (both de Bruijn indices of the
    current scope); every other position is checked with [noccur_between],
    which shifts under binders. *)
Definition is_call (f a : nat) (u w : term) : bool :=
  match u, w with tRel n, tRel m => (n == f) && (m == a) | _, _ => false end.

Fixpoint calls_only (f a : nat) (t : term) : bool :=
  match t with
  | tApp _ _ sB A B u w =>
    if is_call f a u w
    then negb (Sort.is_propositional sB) && noccur_between f 1 A && noccur_between (S f) 1 B
    else calls_only f a u && calls_only f a w && noccur_between f 1 A && noccur_between (S f) 1 B
  | _ => noccur_between f 1 t
  end.

(** Run 294: [repl f a t] replaces each call [f a] of [t] by [tRel f]
    (the slot of [f] then holds the value of the call). *)
Fixpoint repl (f a : nat) (t : term) : term :=
  match t with
  | tApp na sA sB A B u w =>
    if is_call f a u w then tRel f else tApp na sA sB A B (repl f a u) (repl f a w)
  | _ => t
  end.

(** Run 293 side conditions on the inductives the checker matches on.
    [single_declb]: the name is declared once, so the block met through
    [lookup_env] is the one whose least fixed point [genv_of] takes over
    the later declarations (otherwise the container in the model of the
    outer block need not be the one the typing sees).
    [plain_blockb]: the matched body is not propositional (proofs are
    interpreted as [∅], so a node and its fields coincide in the model),
    has no indices, and no constructor has a let-in among its arguments
    (a branch variable is then a field of the matched value). *)
Definition single_declb (Σ : global_env) (kn : kername) : bool :=
  #|filter (fun d => eqb d.1 kn) Σ.(declarations)| == 1.

Definition no_letsb (ctx : context) : bool :=
  forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) ctx.

Definition plain_blockb (Σ : global_env) (ind : inductive) : bool :=
  single_declb Σ ind.(inductive_mind) &&
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => negb (Sort.is_propositional b.(ind_sort)) && (#|b.(ind_indices)| == 0) &&
                forallb (fun c => no_letsb c.(cstr_args)) b.(ind_ctors)
    | None => false
    end
  | _ => false
  end.

(** A block of [list] shape.  Run 295: one parameter, an assumption, and
    the arguments of [cons] are exactly [a : A] and [l : L A] (the head is
    the parameter, the tail the block itself at the parameter), as in the
    [list] of the standard library. *)
Definition cons_argsb (ind : inductive) (args : context) : bool :=
  match args with
  | [dl; da] =>
    (da.(decl_type) == tRel 0) &&
    match dl.(decl_type) with tInd i _ [tRel 1] => i == ind | _ => false end
  | _ => false
  end.

Definition list_shapedb (Σ : global_env) (ind : inductive) : bool :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
    (ind.(inductive_ind) == 0) && (md.(ind_npars) == 1) &&
    (#|md.(ind_params)| == 1) && no_letsb md.(ind_params) &&
    match md.(ind_bodies) with
    | [b] => match b.(ind_ctors) with
             | [cn; cc] => (cn.(cstr_arity) == 0) && (cc.(cstr_arity) == 2) &&
                           (#|cn.(cstr_args)| == 0) && (#|cc.(cstr_args)| == 2) &&
                           cons_argsb ind cc.(cstr_args) &&
                           plain_blockb Σ ind
             | _ => false
             end
    | _ => false
    end
  | _ => false
  end.

Definition pred_noccur (k : nat) (p : predicate term) : bool :=
  forallb (noccur_between k 1) p.(pparams) && forallb (noccur_between k 1) p.(pindices) &&
  noccur_between (#|p.(pcontext)| + k) 1 p.(preturn).

(** An inner fixpoint on a list, the outer [f] being [tRel F] outside it
    and the outer domain being the closed type [T].  Run 294: the types
    are closed, [l : L] with [L = tInd ind u [T]] the list block matched,
    the sorts read by the model are not propositional, the nil branch is
    closed and the cons branch, once its calls [g l'] and [f a] are
    abstracted ([cons_body]), mentions only [l'], [a] and the two calls. *)
Definition cons_body (F : nat) (cb : term) : term := repl (4 + F) 1 (repl 3 0 cb).

(** The cons obligation binds [l' : L; a : T; y : Q; xa : P] (innermost
    first): [l'] and [a] keep their indices, [g l'] (slot 3) moves to 2
    and [f a] (slot [4 + F]) to 3. *)
Definition cons_ren (F : nat) (i : nat) : nat :=
  if i == 3 then 2 else if i == 4 + F then 3 else i.

Definition inner_okb (Σ : global_env) (T : term) (F : nat) (d : def sort term) : bool :=
  (d.(rarg) == 0) &&
  match d.(dtype), d.(dbody) with
  | tProd _ _ sQ L Q, tLambda _ _ s2 A _ (tCase ci p (tRel 0) [bn; bc]) =>
    closedn 0 L && closedn 0 Q && negb (Sort.is_propositional sQ) &&
    negb (Sort.is_propositional s2) && negb (Sort.is_propositional p.(psort)) &&
    (A == L) && (L == tInd ci.(ci_ind) p.(puinst) [T]) &&
    list_shapedb Σ ci.(ci_ind) &&
    (* nil: closed *)
    (#|bn.(bcontext)| == 0) && closedn 0 bn.(bbody) &&
    (* under [cons a l']: [l'] = 0, [a] = 1, [l] = 2, [g] = 3, [f] = F + 4 *)
    (#|bc.(bcontext)| == 2) && calls_only 3 0 bc.(bbody) &&
    calls_only (4 + F) 1 (repl 3 0 bc.(bbody)) &&
    let c := cons_body F bc.(bbody) in
    closedn (5 + F) c && noccur_between 2 1 c && noccur_between 4 F c
  | _, _ => false
  end.

(** A let returning its value can delimit an ambient method in the
    generated outer obligation. Its interpretation depends only on
    [b]. Reconstructing [b] from outside the branch guarantees that it
    is independent of every local binder, including the recursive one. *)
Definition local_valueb (n : nat) (b t : term) :=
  (t == tRel 0) && (lift0 n (subst (repeat (tRel 0) n) 0 b) == b).

(** A branch body with [k] fields, the outer [f] being [tRel F]. *)
Fixpoint branch_okb (Σ : global_env) (T : term) (F k : nat) (t : term) : bool :=
  match t with
  | tLetIn _ _ b A x B =>
    noccur_between F 1 t ||
    (noccur_between F 1 A && (B == lift0 1 A) && local_valueb (S F) b x)
  | tConstruct _ _ _ args => forallb (branch_okb Σ T F k) args
  | tApp _ _ sB A B u w =>
    noccur_between F 1 A && noccur_between (S F) 1 B &&
    match u, w with
    | tFix [d] 0, tRel j => negb (Sort.is_propositional sB) && (j <? k) && inner_okb Σ T F d
    | _, _ => branch_okb Σ T F k u && branch_okb Σ T F k w
    end
  | _ => noccur_between F 1 t
  end.

(** Run 297: the leaves of a branch body are its applications
    [tFix [d] 0 · tRel j], in the order [branch_okb] meets them;
    [repl_leaves F] replaces each of them by [tRel F]. *)
Fixpoint leaves (t : term) : list (term * nat) :=
  match t with
  | tConstruct _ _ _ args => concat (map leaves args)
  | tApp _ _ _ _ _ u w =>
    match u, w with
    | tFix [_] 0, tRel j => [(u, j)]
    | _, _ => leaves u ++ leaves w
    end
  | _ => []
  end.

Fixpoint repl_leaves (F : nat) (t : term) : term :=
  match t with
  | tConstruct i c u args => tConstruct i c u (map (repl_leaves F) args)
  | tApp na sA sB A B u w =>
    match u, w with
    | tFix [_] 0, tRel _ => tRel F
    | _, _ => tApp na sA sB A B (repl_leaves F u) (repl_leaves F w)
    end
  | _ => t
  end.

(** The domain [L] and the codomain [(sQ, Q)] of an inner fixpoint. *)
Definition fix_dom (u : term) : term :=
  match u with tFix [d] _ => match d.(dtype) with tProd _ _ _ L _ => L | _ => tRel 0 end | _ => tRel 0 end.
Definition fix_codom (u : term) : option (sort * term) :=
  match u with tFix [d] _ => match d.(dtype) with tProd _ _ sQ _ Q => Some (sQ, Q) | _ => None end | _ => None end.

(** The codomain of the first leaf of the branches. *)
Definition brs_codom (brs : list (branch term)) : option (sort * term) :=
  match concat (map (fun br => leaves br.(bbody)) brs) with
  | (u, _) :: _ => fix_codom u
  | [] => None
  end.

Definition ctor_args_of (Σ : global_env) (ind : inductive) (k : nat) : option context :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => option_map cstr_args (nth_error b.(ind_ctors) k)
    | None => None
    end
  | _ => None
  end.

(** Run 297 side conditions of the outer obligation, for the branch of
    the [k]-th constructor: all its leaves are the same term, their inner
    fixpoint has codomain [(sQ, Q)], and the field [j] they are applied to
    is declared with the type [L] of the inner fixpoint's argument (so its
    value is a list of elements of the matched inductive). *)
Definition leaves_okb (Σ : global_env) (ind : inductive) (sQ : sort) (Q : term) (k : nat)
    (br : branch term) : bool :=
  match leaves br.(bbody) with
  | [] => true
  | (u, j) :: ls =>
    forallb (fun l => (l.1 == u) && (l.2 == j)) ls &&
    match fix_codom u with
    | Some (sQ', Q') => (tSort sQ' == tSort sQ) && (Q' == Q)
    | None => false
    end &&
    match ctor_args_of Σ ind k with
    | Some args => match nth_error args j with
                   | Some dcl => dcl.(decl_type) == fix_dom u
                   | None => false
                   end
    | None => false
    end
  end.

Fixpoint brs_leaves_okb (Σ : global_env) (ind : inductive) (sQ : sort) (Q : term) (k : nat)
    (brs : list (branch term)) : bool :=
  match brs with
  | [] => true
  | br :: brs => leaves_okb Σ ind sQ Q k br && brs_leaves_okb Σ ind sQ Q (S k) brs
  end.

(** The outer definition: [λ x : T. match x with .. end] at a closed
    product [T -> P].  Run 293: [rarg d] must be [0]. With a parameter
    before the tree, a partial call [f a] passes [calls_only] and can be
    applied to the original tree: [f n (node [a]) = S (f a (node [a]))]
    has no solution in [nat].  Run 296: [T] is the matched inductive
    ([T = tInd ind u pars] of the [match]).  Run 297: there is at least one
    leaf, and [brs_leaves_okb] holds at the codomain of the first one. *)
Definition outer_okb (Σ : global_env) (d : def sort term) : bool :=
  (d.(rarg) == 0) &&
  match d.(dtype), d.(dbody) with
  | tProd _ sT sP T P, tLambda _ _ _ _ _ (tCase ci p (tRel 0) brs) =>
    closedn 0 T && closedn 0 P &&
    negb (Sort.is_propositional sT) && negb (Sort.is_propositional sP) &&
    plain_blockb Σ ci.(ci_ind) && pred_noccur 1 p &&
    (T == tInd ci.(ci_ind) p.(puinst) p.(pparams)) &&
    forallb (fun br => branch_okb Σ T (S #|br.(bcontext)|) #|br.(bcontext)| br.(bbody)) brs &&
    match brs_codom brs with
    | Some (sQ, Q) => brs_leaves_okb Σ ci.(ci_ind) sQ Q 0 brs
    | None => false
    end
  | _, _ => false
  end.

(** Run 308 side conditions (user decision 2026-12-17), checked next to
    [outer_okb]: (1) the outer [match] is at the empty universe instance;
    (2) the matched inductive has no parameters ([pparams] empty and
    [ind_npars = 0]); (3) the [match] has one branch per constructor;
    (4) all the leaves share the same domain [L] (so the same list type
    [tInd lst pu' [T]]); (5) the universe instance [pu'] of that list type
    is closed ([closedu_instance 0]: no universe variable). *)
Definition is_nilb {A} (l : list A) : bool := match l with [] => true | _ => false end.

Definition ctors_countb (Σ : global_env) (ind : inductive) (n : nat) : bool :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
    (md.(ind_npars) == 0) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => #|b.(ind_ctors)| == n
    | None => false
    end
  | _ => false
  end.

Definition leaf_doms (brs : list (branch term)) : list term :=
  map (fun l => fix_dom l.1) (concat (map (fun br => leaves br.(bbody)) brs)).

Definition closed_inst_domb (L : term) : bool :=
  match L with tInd _ u _ => closedu_instance 0 u | _ => false end.

Definition outer_sideb (Σ : global_env) (d : def sort term) : bool :=
  match d.(dbody) with
  | tLambda _ _ _ _ _ (tCase ci p (tRel 0) brs) =>
    is_nilb p.(puinst) && is_nilb p.(pparams) && ctors_countb Σ ci.(ci_ind) #|brs| &&
    match leaf_doms brs with
    | L :: Ls => forallb (fun L' => L' == L) Ls && closed_inst_domb L
    | [] => false
    end
  | _ => false
  end.

Definition nested_listb (Σ : global_env) (mfix : mfixpoint) : bool :=
  match mfix with [d] => outer_okb Σ d && outer_sideb Σ d | _ => false end.

(** ** The obligations of a nested fixpoint (run 294)

    For each inner fixpoint [fix g (l : L) : Q := match l with nil => e_nil
    | cons a l' => e_cons end] of a branch, with the outer [f : T -> P]:
    - nil: [⊢ e_nil : Q];
    - cons: [l' : L, a : T, y : Q, xa : P ⊢ e_cons[g l' := y, f a := xa] : Q].
    These are what the typing of the fixpoint must provide on top of its
    body: a step of the inner recursion is typed knowing only that the
    recursive results are in their types. *)
Definition ob_bind (s : sort) (A : term) : context_decl :=
  vass (mkBindAnn nAnon (relevance_of_sort s)) s A.

Definition inner_obligations (T P : term) (sT sP : sort) (F : nat) (d : def sort term) :
    list fix_obligation :=
  match d.(dtype), d.(dbody) with
  | tProd _ sL sQ L Q, tLambda _ _ _ _ _ (tCase _ _ _ [bn; bc]) =>
    [mk_fix_obligation [] bn.(bbody) Q sQ;
     mk_fix_obligation [ob_bind sL L; ob_bind sT T; ob_bind sQ Q; ob_bind sP P]
       (rename (cons_ren F) (cons_body F bc.(bbody))) Q sQ]
  | _, _ => []
  end.

Fixpoint branch_obligations (T P : term) (sT sP : sort) (F : nat) (t : term) : list fix_obligation :=
  match t with
  | tConstruct _ _ _ args => concat (map (branch_obligations T P sT sP F) args)
  | tApp _ _ _ _ _ u w =>
    match u, w with
    | tFix [d] 0, tRel _ => inner_obligations T P sT sP F d
    | _, _ => branch_obligations T P sT sP F u ++ branch_obligations T P sT sP F w
    end
  | _ => []
  end.

(** Run 297: the outer obligation [x : T, y : Q ⊢ match x with .. end : P],
    each leaf of a branch replaced by [y] (the slot of [f] in the body):
    a step of the outer recursion is typed knowing only that the value of
    the branch's inner fixpoint is in [Q].  It is the last obligation. *)
Definition outer_obligation (sT sP : sort) (T P : term) (ci : case_info) (p : predicate term)
    (brs : list (branch term)) : list fix_obligation :=
  match brs_codom brs with
  | Some (sQ, Q) =>
    [mk_fix_obligation [ob_bind sT T; ob_bind sQ Q]
       (tCase ci p (tRel 0)
          (map (fun br => {| bcontext := br.(bcontext);
                             bbody := repl_leaves (S #|br.(bcontext)|) br.(bbody) |}) brs))
       P sP]
  | None => []
  end.

Definition nested_obligations (mfix : mfixpoint) : list fix_obligation :=
  match mfix with
  | [d] =>
    match d.(dtype), d.(dbody) with
    | tProd _ sT sP T P, tLambda _ _ _ _ _ (tCase ci p _ brs) =>
      concat (map (fun br => branch_obligations T P sT sP (S #|br.(bcontext)|) br.(bbody)) brs) ++
      outer_obligation sT sP T P ci p brs
    | _, _ => []
    end
  | _ => []
  end.

Definition list_nested_guard : GuardChecker :=
  {| guard := fun b Σ Γ mfix =>
       match b with
       | Fix => @guard structural_guard_checker Fix Σ Γ mfix \/ nested_listb Σ.1 mfix = true
       | CoFix => False
       end;
     guard_obligations := fun Σ mfix =>
       if nested_listb Σ.1 mfix then nested_obligations mfix else FixShape.fix_obligation_list Σ.1 mfix;
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.

(** The guard is decidable. *)
Definition list_nested_guardb (b : FixCoFix) (Σ : global_env_ext) (mfix : mfixpoint) : bool :=
  match b with
  | Fix => GuardDef.structural_guard Fix Σ.1 mfix || nested_listb Σ.1 mfix
  | CoFix => false
  end.

Lemma list_nested_guardb_spec b Σ Γ mfix :
  @guard list_nested_guard b Σ Γ mfix <-> list_nested_guardb b Σ mfix = true.
Proof.
  destruct b; cbn; [|split; [intros []|discriminate]].
  rw orb_true_iff (structural_guard_spec Fix Σ Γ mfix). reflexivity.
Qed.

Lemma list_nested_rejects_cofix Σ Γ mfix : @cofix_guard list_nested_guard Σ Γ mfix -> False.
Proof. intros []. Qed.

(** Off the nested class, the obligations are the structural ones. *)
Lemma list_nested_obligations Σ mfix :
  nested_listb Σ.1 mfix = false ->
  @guard_obligations list_nested_guard Σ mfix = FixShape.fix_obligation_list Σ.1 mfix.
Proof. cbn. intros ->. reflexivity. Qed.

End NestedListGuard.
