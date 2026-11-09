(* Distributed under the terms of the MIT license. *)
(** Direct Template conversion with recursive calls recorded by rocq-partial.
    No fuel, annotated syntax, or computational deep normalization is used.
    Structural comparison with finite surface probes is a total shortcut;
    all reduction and typed comparisons are recursive calls in the partial fixed point.
    [None] is a failed syntax/metadata/oracle query; divergence is represented
    separately by the domain of the partial fixed point. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateSyntaxEquality PartialFixpoint.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From Stdlib Require Import ssreflect ssrbool.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Inductive template_request :=
| request_whnf (Γ : E.context) (t : T.term)
| request_infer (Γ : E.context) (t : T.term)
| request_sort (Γ : E.context) (t : T.term)
| request_compare (Γ : E.context) (A : T.term) (s : sort) (t u : T.term)
| request_neutral (Γ : E.context) (t u : T.term).
Definition template_response (q : template_request) : Type :=
 match q with
 | request_whnf _ _ | request_infer _ _ => option T.term
 | request_sort _ _ => option sort
 | _ => option bool
 end.

(** A total positive shortcut. One surface step is probed at each original
    syntax node; recursive calls visit only original subterms. In particular,
    the result of beta reduction is never fed back into this recursion. *)
Import T B.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Fixpoint template_partial_shortcut (x y : term) : bool :=
  if eqb_template_term x y then true else
  let surface :=
    match template_surface_step x, template_surface_step y with
    | Some x', Some y' =>
      eqb_template_term x' y || eqb_template_term x y' || eqb_template_term x' y'
    | Some x', None => eqb_template_term x' y
    | None, Some y' => eqb_template_term x y'
    | None, None => false
    end in
  if surface then true else
  match x, y with
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m &&& lazy_forallb2 template_partial_shortcut xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' &&& template_partial_shortcut t t' &&& template_partial_shortcut A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut A A' &&& template_partial_shortcut B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut b b' &&& template_partial_shortcut A A' &&& template_partial_shortcut t t'
  | tApp f args, tApp f' args' =>
      template_partial_shortcut f f' &&& lazy_forallb2 template_partial_shortcut args args'
  | tConst c u, tConst c' u' => eqb c c' &&& eqb u u'
  | tInd i u, tInd i' u' => eqb i i' &&& eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' &&& eqb k k' &&& eqb u u'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' &&& lazy_forallb2 template_partial_shortcut p.(pparams) p'.(pparams) &&
      eqb p.(puinst) p'.(puinst) &&& lazy_forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) p.(pcontext) p'.(pcontext) &&
      template_partial_shortcut p.(preturn) p'.(preturn) &&&
      match p.(pinvert), p'.(pinvert) with
      | Some l, Some l' => lazy_forallb2 template_partial_shortcut l l'
      | None, None => true
      | _, _ => false
      end &&& template_partial_shortcut c c' &&
      lazy_forallb2 (fun b b' => lazy_forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) b.(bcontext) b'.(bcontext) &&
        template_partial_shortcut b.(bbody) b'.(bbody)) brs brs'
  | tProj pr c, tProj pr' c' => eqb pr pr' &&& template_partial_shortcut c c'
  | tFix ds n, tFix ds' n'
  | tCoFix ds n, tCoFix ds' n' =>
      eqb n n' &&& lazy_forallb2 (fun d d' =>
        template_partial_shortcut d.(dtype) d'.(dtype) &&& template_partial_shortcut d.(dbody) d'.(dbody) &&
        eqb d.(rarg) d'.(rarg) &&& eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance)) ds ds'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' &&& lazy_forallb2 template_partial_shortcut xs xs' &&
      template_partial_shortcut d d' &&& template_partial_shortcut A A'
  | tNat i n, tNat j m => eqb i j &&& eqb n m
  | _, _ => false
  end.

Module TemplatePartial.
Definition action X := orec template_request template_response (option X).
Definition lift_option {X} (x : option X) : action X := o_ret x.
Local Coercion lift_option : option >-> action.

Definition action_bind {X Y} (a : action X) (k : X -> action Y) : action Y :=
 orec_bind a (fun x => match x with Some x => k x | None => o_ret None end).
Definition action_map {X Y} (f : X -> Y) (a : action X) : action Y :=
 action_bind a (fun x => o_ret (Some (f x))).
Definition action_and (a : action bool) (k : unit -> action bool) : action bool :=
 action_bind a (fun b => if b then k tt else o_ret (Some false)).
Local Notation "x &&? y" := (action_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (action_bind a (fun x => b)) (at level 10, x pattern, a at level 100, b at level 200).
Definition call_whnf Γ t : action T.term := o_rec (request_whnf Γ t) o_ret.
Definition infer Γ t : action T.term := o_rec (request_infer Γ t) o_ret.
Definition sort_of Γ t : action sort := o_rec (request_sort Γ t) o_ret.
Definition compare Γ A s t u : action bool := o_rec (request_compare Γ A s t u) o_ret.
Definition p_compare_types
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 Γ A B : action bool :=
 compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B.

(** Lean's [Nat] literals. The term of an operation's result: a literal of
    [ind], or a constructor of the registered [Bool] ([reduce_bin_nat_pred]).
    Without a registered [Bool] the result is not expressible. *)
Definition nat_result_term (universes : template_universe_comparison) (ind : inductive)
 (r : NatLit.nat_result) : option T.term :=
 match r with
 | NatLit.RNat n => Some (T.tNat ind n)
 | NatLit.RBool b =>
   option_map (fun kn => T.tConstruct {| inductive_mind := kn; inductive_ind := 0 |} (if b then 1 else 0) [])
     universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_bool)
 end.

(** A literal is read as [Nat.zero] or [Nat.succ] of a literal through
    [AstUtils.nat_construct_view] ([nat_lit_to_constructor]), shared with the
    Lean importer's weak-head evaluation. *)

(** The head and arguments of a weak head normal form, a literal being read
    through its constructor view. *)
Definition nat_decompose_app (t : T.term) : T.term * list T.term :=
 match t with
 | T.tNat ind n => nat_construct_view ind n
 | _ => AstUtils.decompose_app t
 end.

Lemma nat_decompose_app_other t :
 (match t with T.tNat _ _ => False | _ => True end) ->
 nat_decompose_app t = AstUtils.decompose_app t.
Proof. destruct t; easy. Qed.

Lemma nat_decompose_app_mkApps_construct ind k inst args :
 nat_decompose_app (T.mkApps (T.tConstruct ind k inst) args) =
 AstUtils.decompose_app (T.mkApps (T.tConstruct ind k inst) args).
Proof. destruct args; reflexivity. Qed.

Lemma nat_decompose_app_mkApps_cofix ds idx args :
 nat_decompose_app (T.mkApps (T.tCoFix ds idx) args) =
 AstUtils.decompose_app (T.mkApps (T.tCoFix ds idx) args).
Proof. destruct args; reflexivity. Qed.

Section Algorithm.
(** The engine reads declarations through an abstract reader [lk]
    (review fix F1): the list instance is [template_lookup Σ], to which a
    declaration list coerces, and the checker's indexed environment provides
    [fe_lookup fe]. Pointwise-equal readers give [orec_eq] steps
    ([step_reader_agree]). *)
Context (lk : template_reader) (universes : template_universe_comparison).
Fixpoint p_apply_type
 (head : E.context -> T.term -> action T.term) (Γ : E.context)
 (A : T.term) (args : list T.term) : action T.term :=
 match args with
 | [] => Some A
 | a :: args =>
   let* A' := head Γ A in
   match A' with
   | T.tProd _ _ B => p_apply_type head Γ (T.subst0 [a] B) args
   | _ => None
   end
 end.

(** Read only Template types. Ordinary cases without stored indices retain
    the constructor-view fallback of the reference reader. *)
Definition p_infer_step
 (head : E.context -> T.term -> action T.term)
 (sort_of : E.context -> T.term -> action sort)
 (infer : E.context -> T.term -> action T.term)
 (Γ : E.context) (t : T.term) : action T.term :=
 match t with
 | T.tRel k => option_map (fun d => T.lift (S k) 0 d.(B.decl_type)) (nth_error Γ k)
 | T.tSort s => Some (T.tSort (Sort.super s))
 | T.tCast _ _ A => Some A
 | T.tProd na A B =>
   let* sa := sort_of Γ A in
   let* sb := sort_of (E.vass na A :: Γ) B in
   Some (T.tSort (Sort.sort_of_product sa sb))
 | T.tLambda na A body =>
   action_map (T.tProd na A) (infer (E.vass na A :: Γ) body)
 | T.tLetIn na b A body =>
   action_map (T.subst0 [b]) (infer (E.vdef na b A :: Γ) body)
 | T.tApp f args =>
   let* A := infer Γ f in
   p_apply_type head Γ A args
 | T.tConst kn inst =>
   let* d := lk kn in
   match d with E.ConstantDecl cb => Some (subst_instance inst cb.(E.cst_type)) | _ => None end
 | T.tInd ind inst =>
   let* (_,id) := template_inductive_with lk ind in Some (subst_instance inst id.(E.ind_type))
 | T.tConstruct ind k inst =>
   let* (md,cd) := template_constructor_with lk ind k in Some (template_constructor_type ind inst md cd)
 | T.tCase ci p c _ =>

   match p.(T.pinvert) with
   | Some indices =>
     let* (md,id) := template_inductive_with lk ci.(ci_ind) in
     template_motive_application ci md id p indices c
   | None =>
     let shown :=
       let* c' := head Γ c in
       let '(h,args) := AstUtils.decompose_app c' in
       match h with T.tConstruct ind k inst =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive_with lk ind in
           let* cd := nth_error id.(E.ind_ctors) k in
           template_constructor_indices ind inst md cd
             (firstn ci.(ci_npar) args) (skipn ci.(ci_npar) args)
         else None
       | _ => None end in
     orec_bind shown (fun shown => match shown with
     | Some indices =>
       let* (md,id) := template_inductive_with lk ci.(ci_ind) in
       template_motive_application ci md id p indices c
     | None =>
       let* C := infer Γ c in let* C' := head Γ C in
       let '(head,args) := AstUtils.decompose_app C' in
       match head with T.tInd ind _ =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive_with lk ind in
           template_motive_application ci md id p (skipn ci.(ci_npar) args) c
         else None
       | _ => None end
     end)
   end
 | T.tProj pr c =>
   let* C := infer Γ c in let* C' := head Γ C in
   let '(head,args) := AstUtils.decompose_app C' in
   match head with T.tInd ind inst =>
     if eqb ind pr.(proj_ind) then
       let* (md,id) := template_inductive_with lk ind in
       let* pd := nth_error id.(E.ind_projs) pr.(proj_arg) in
       Some (template_projection_type inst pd c (firstn pr.(proj_npars) args))
     else None
   | _ => None end
 | T.tFix ds idx | T.tCoFix ds idx => option_map B.dtype (nth_error ds idx)
 (* Literals are typed by the primitive types the environment registers. *)
 | T.tInt _ => option_map (fun c => T.tConst c []) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_int63)
 | T.tFloat _ => option_map (fun c => T.tConst c []) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_float64)
 | T.tString _ => option_map (fun c => T.tConst c []) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_string)
 | T.tArray u _ _ A =>
   option_map (fun c => T.mkApps (T.tConst c [u]) [A]) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_array)
 | T.tNat ind _ => Some (natT ind)
 | _ => None
 end.

(** Iota and SProp singleton reduction share the comparison fixed point:
    the singleton guard is a recursive typed comparison, not a separate search. *)
(** The singleton guard has already accepted. Materialize its projections
    and continue only when the reduct differs syntactically from the case. *)
Definition p_singleton_finish
 (reduce : E.context -> T.term -> action T.term)
 (Γ : E.context) ci (p : T.predicate T.term) c brs cd (br : T.branch T.term) fields : action T.term :=
 let t := T.tCase ci p c brs in
 let projections := template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args)) (List.length fields) fields in
         let* values := template_context_values fields (List.rev projections) in
         let reduct := T.subst0 values br.(T.bbody) in
         if eqb_template_term reduct t then lift_option (Some t) else reduce Γ reduct.

Definition p_case_step
 (reduce : E.context -> T.term -> action T.term)
 (sort_of : E.context -> T.term -> action sort)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 (Γ : E.context) ci (p : T.predicate T.term) c brs : action T.term :=
 let t := T.tCase ci p c brs in
   let* (md,id) := template_inductive_with lk ci.(ci_ind) in
   match id.(E.ind_relevance) with
   | Irrelevant =>
     match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
     | [cd],[br],IntoAny =>

       let* indices := p.(T.pinvert) in
       let* result := template_motive_application ci md id p indices c in
       let* (fields,branchType) := template_branch_application ci md id p cd 0 br.(T.bcontext) in
       let branchΓ := fields ++ Γ in
       let result := T.lift (List.length fields) 0 result in
       let* guard := p_compare_types compare branchΓ result branchType in
       if template_constructor_fields_are_proofs cd && guard then
         p_singleton_finish reduce Γ ci p c brs cd br fields
       else Some t
     | _,_,_ => Some t
     end
   | Relevant =>
     let* c' := reduce Γ c in
     let '(head,args) := nat_decompose_app c' in
     match head with
     | T.tConstruct ind k inst =>
       if eqb ind ci.(ci_ind) then
       let* same := universes.(template_instance_compare) inst p.(T.puinst) in
       if same then
       let* br := nth_error brs k in
       let* cd := nth_error id.(E.ind_ctors) k in
       let* fields := template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) in
       let* values := template_context_values fields (skipn ci.(ci_npar) args) in
       reduce Γ (T.subst0 values br.(T.bbody))
       else None
       else None
     | T.tCoFix _ _ => None
     | _ => Some (T.tCase ci p c' brs)
     end
   end.

(** Lean's quotient eliminators. [Quot.lift] applied to at least six
    arguments (resp. [Quot.ind], five) reduces when its sixth (fifth)
    argument exposes a [Quot.mk] spine: the result applies the fourth
    argument to the matched element and the remaining arguments. As for a
    fixpoint, the relevance of the matched argument is read off the
    eliminator's declared type, and an irrelevant one blocks. *)
Definition template_quot_relevance (cb : E.constant_body) inst matched : option relevance :=
 option_map binder_relevance
   (template_telescope_binder matched (subst_instance inst cb.(E.cst_type))).

Definition p_quot_mk_spine (t : T.term) : option T.term :=
 let '(head,margs) := AstUtils.decompose_app t in
 match head,margs with
 | T.tConst mk _,[_; _; m3] =>
   match lk mk with
   | Some (E.ConstantDecl cb) =>
     match cb.(E.cst_quot) with Some MetaRocq.Common.Environment.QuotMk => Some m3 | _ => None end
   | _ => None end
 | _,_ => None end.

Definition p_quot_step Γ f (cb : E.constant_body) inst args matched : action T.term :=
 match nth_error args matched with
 | None => Some (T.mkApps f args)
 | Some arg =>
   let* relevance := template_quot_relevance cb inst matched in
   match relevance with
   | Irrelevant => Some (T.mkApps f args)
   | Relevant =>
     let* arg' := call_whnf Γ arg in
     let args' := firstn matched args ++ arg' :: skipn (S matched) args in
     match p_quot_mk_spine arg',nth_error args 3 with
     | Some m3,Some fn => call_whnf Γ (T.mkApps fn (m3 :: skipn (S matched) args))
     | _,_ => Some (T.mkApps f args') end
   end
 end.

(** Exposing a head and consuming its pending eliminations are separate
    operations, so their graph proofs compose without a common budget. *)
Definition p_application_step Γ f args : action T.term :=
 match f,args with
   | T.tLambda _ _ body,a::rest => call_whnf Γ (T.mkApps (T.subst0 [a] body) rest)
   (* [Nat.succ] of a literal folds ([reduce_nat], one argument); otherwise
      the original argument is kept. *)
   | T.tConstruct ind 1 _,[a] =>
     if template_nat_registered universes ind then
       let* a' := call_whnf Γ a in
       match nat_value_of a' with
       | Some (_,n) =>
         match NatLit.succ_checked_at universes.(template_nat_cap) n with
         | Some m => Some (T.tNat ind m)
         | None => lift_option (NatLit.nat_cap_declined (@None T.term))
         end
       | None => Some (T.mkApps f [a])
       end
     else Some (T.mkApps f [a])
   (* A flagged [Nat] operation on two literals is computed ([reduce_nat],
      two arguments); otherwise it is delta-unfolded with the original
      arguments. Flagged operations are opaque to [whnf_step]'s delta. *)
   | T.tConst kn inst,_ =>
     match template_nat_role universes kn with
     | Some (NatLit.RoleOp op) =>
       let delta (_ : unit) : action T.term :=
         match lk kn with
         | Some (E.ConstantDecl cb) =>
           match cb.(E.cst_body) with
           | Some body => call_whnf Γ (T.mkApps (subst_instance inst body) args)
           | None => Some (T.mkApps f args)
           end
         | _ => Some (T.mkApps f args)
         end in
       match args with
       | [a; b] =>
         let* a' := call_whnf Γ a in
         let* b' := call_whnf Γ b in
         match nat_value_of a', nat_value_of b' with
         | Some (ind,x), Some (_,y) =>
           match NatLit.nat_op_checked_at universes.(template_nat_cap) op x y with
           | Some r => lift_option (NatLit.nat_op_fired (nat_result_term universes ind r))
           | None => lift_option (NatLit.nat_cap_declined (@None T.term))
           end
         | _, _ => delta tt
         end
       | _ => delta tt
       end
     | _ =>
     if template_quot_registered universes kn then
     (match lk kn with
     | Some (E.ConstantDecl cb) =>
       match cb.(E.cst_quot) with
       | Some MetaRocq.Common.Environment.QuotLift => p_quot_step Γ f cb inst args 5
       | Some MetaRocq.Common.Environment.QuotInd => p_quot_step Γ f cb inst args 4
       | _ => Some (T.mkApps f args) end
     | _ => Some (T.mkApps f args) end : action T.term)
     else lift_option (Some (T.mkApps f args))
     end
   | T.tFix ds idx,_ =>
     let* (rarg,body) := template_unfold false ds idx in
     match nth_error args rarg with
     | None => Some (T.mkApps f args)
     | Some arg =>
       let* relevance := template_fix_relevance ds idx in
       match relevance with
       | Irrelevant => Some (T.mkApps f args)
       | Relevant =>
         let* arg' := call_whnf Γ arg in
         let '(head,_) := AstUtils.decompose_app arg' in
         let args' := firstn rarg args ++ arg' :: skipn (S rarg) args in
         match head with
         | T.tConstruct _ _ _ | T.tNat _ _ => call_whnf Γ (T.mkApps body args')
         | _ => Some (T.mkApps f args') end
       end
     end
   | _,_ => Some (T.mkApps f args)
   end.

Definition p_projection_step Γ pr c' : action T.term :=
 let '(head,args) := AstUtils.decompose_app c' in
   match head with
   | T.tConstruct ind _ _ =>
     if eqb ind pr.(proj_ind) then
       let* field := nth_error args (pr.(proj_npars) + pr.(proj_arg)) in call_whnf Γ field
     else None
   | T.tCoFix ds idx =>
     let* (_,body) := template_unfold true ds idx in
     call_whnf Γ (T.tProj pr (T.mkApps body args))
   | _ => Some (T.tProj pr c') end.

Definition whnf_step Γ t : action T.term :=
 match t with
 | T.tNat _ _ => Some t
 (* [Nat.zero] folds to the literal [0]. *)
 | T.tConstruct ind 0 _ =>
   if template_nat_registered universes ind then Some (T.tNat ind (NatLit.of_N 0)) else Some t
 | T.tCast t _ _ => call_whnf Γ t
 | T.tLetIn _ b _ body => call_whnf Γ (T.subst0 [b] body)
 | T.tRel k =>
   match nth_error Γ k with
   | Some d => match d.(B.decl_body) with
     | Some body => call_whnf Γ (T.lift (S k) 0 body)
     | None => Some t end
   | None => None end
 | T.tConst kn inst =>
   match template_nat_role universes kn with
   | Some (NatLit.RoleOp _) => Some t
   | _ =>
   let* d := lk kn in
   match d with
   | E.ConstantDecl cb => match cb.(E.cst_body) with
     | Some body => call_whnf Γ (subst_instance inst body)
     | None => Some t end
   | _ => None end
   end
 | T.tApp f args =>
   let* f' := call_whnf Γ f in
   let '(f',prefix) := AstUtils.decompose_app f' in
   let args := prefix ++ args in
   p_application_step Γ f' args
 | T.tCase ci p c brs =>
   p_case_step (call_whnf) (sort_of) compare Γ ci p c brs
 | T.tProj pr c =>
   let* c' := call_whnf Γ c in
   p_projection_step Γ pr c'
 | _ => Some t
 end.

End Algorithm.

Definition step (lk : template_reader) universes (q : template_request) :
 orec template_request template_response (template_response q) :=
 match q with
 | request_whnf Γ t => whnf_step lk universes Γ t
 | request_infer Γ t => p_infer_step lk universes call_whnf sort_of infer Γ t
 | request_sort Γ A =>
   let* sortType := infer Γ A in let* sortHead := call_whnf Γ sortType in
   match sortHead with T.tSort s => Some s | _ => None end
 | request_compare _ _ _ _ _ | request_neutral _ _ _ => o_ret None
 end.
End TemplatePartial.
