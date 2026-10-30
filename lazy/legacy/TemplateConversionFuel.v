(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateConversion]

    The definitions and proofs of [TemplateConversion] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateConversionFuel] is a superset of [TemplateConversion];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Export TemplateConversion.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Open Scope type_scope.
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).
Fixpoint template_compare_list {X : Type} (compare : X -> X -> option bool) (xs ys : list X) :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys => compare x y &&? template_compare_list compare xs ys
 | _,_ => Some false end.
(** The entire type pass precedes the body pass. Its acceptance justifies
    transporting the right bodies into the left recursive context. *)
Definition template_compare_block
 (compare_type : T.term -> T.term -> option bool)
 (compare_body : B.def T.term -> T.term -> T.term -> option bool)
 (ds es : B.mfixpoint T.term) : option bool :=
 template_compare_list (fun d e =>
   if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance) then
     compare_type d.(B.dtype) e.(B.dtype) else Some false) ds es &&?
 template_compare_list (fun d e => compare_body d d.(B.dbody) e.(B.dbody)) ds es.

From MetaRocq.Lazy Require Export TemplateSyntacticShortcut.

Import MetaRocq.SafeChecker.TemplateConversion.TemplateSyntacticComparison
  MetaRocq.Lazy.TemplateSyntacticShortcut.TemplateSyntacticComparison.
(** Keep the fast decisions outside the recursive worker so their proofs
    do not need to unfold the mutually recursive evaluator and type reader. *)
Definition template_compare_with fuel
 (later : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ A s t u : option bool :=
 if template_syntax_equal fuel t u then Some true else
 if Sort.is_sprop s then Some true else later Γ A s t u.
(** Comparing types uses the sort view. Its universe is never inspected by
    the worker, so a fixed representative avoids inferring either type's sort. *)
Definition template_compare_types
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ A B : option bool :=
 compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B.
(** Two recursive blocks are compared at what they declare: the types as
    types, and each body at its definition's type lifted over the block, at
    the sort its binder's relevance determines. No type is inferred. *)
Definition template_compare_recursive_block
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ (ds es : B.mfixpoint T.term) : option bool :=
 let bodyΓ := template_fix_context ds ++ Γ in
 template_compare_block (template_compare_types compare Γ)
   (fun d => compare bodyΓ (T.lift (List.length ds) 0 d.(B.dtype))
     (template_relevance_sort d.(B.dname).(binder_relevance))) ds es.
Fixpoint template_compare_telescope
 (compare : T.term -> sort -> T.term -> T.term -> option bool)
 (values : list T.term) (tel : E.context) (xs ys : list T.term) : option bool :=
 match tel with
 | [] => match xs,ys with [],[] => Some true | _,_ => Some false end
 | d :: tel =>
   match d.(B.decl_body) with
   | Some body => template_compare_telescope compare (T.subst0 values body :: values) tel xs ys
   | None =>
     match xs,ys with
     | x :: xs,y :: ys =>
       compare (T.subst values 0 d.(B.decl_type))
         (template_relevance_sort d.(B.decl_name).(binder_relevance)) x y &&?
       template_compare_telescope compare (x :: values) tel xs ys
     | _,_ => Some false
     end
   end
 end.
(** Inferring the left type alone does not justify proof irrelevance for
    the right input: indexed scrutinees may inhabit different propositions.
    Type agreement is checked before comparing their inhabitants. *)
Definition template_compare_typed fuel
 (infer : E.context -> T.term -> option T.term)
 (sort_of : E.context -> T.term -> option sort)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ t u : option bool :=
 if template_syntax_equal fuel t u then Some true else
 let* A := infer Γ t in let* s := sort_of Γ A in let* B := infer Γ u in
 compare Γ (T.tSort s) (Sort.super s) A B &&? compare Γ A s t u.

Section Algorithm.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
(** One value-comparison step, parameterized by the operations at the
    smaller budget. Keeping this equation separate exposes recursive premises
    without unfolding the entire mutual evaluator in the correctness proof. *)
Definition template_compare_step
 (head : E.context -> T.term -> option T.term)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 (neutral : E.context -> T.term -> T.term -> option bool)
 (Γ : E.context) (A : T.term) (s : sort) (t u : T.term) : option bool :=
   let* A' := head Γ A in
   match A' with
   | T.tProd na dom cod =>
     (* The applications inhabit the codomain, which is a proof exactly when
        the product is, so they are compared at the product's own sort. *)
     let Γ' := E.vass na dom :: Γ in
     compare Γ' cod s
       (T.mkApps (T.lift 1 0 t) [T.tRel 0]) (T.mkApps (T.lift 1 0 u) [T.tRel 0])
   | _ =>
     let* t' := head Γ t in let* u' := head Γ u in
     let '(head,args) := AstUtils.decompose_app A' in
     let compare_heads := fun _ =>
       match t',u' with
       | T.tSort x,T.tSort y => universes.(template_sort_compare) x y
       | T.tProd na dom cod,T.tProd na' dom' cod' =>
         if eqb na.(binder_relevance) na'.(binder_relevance) then
           template_compare_types compare Γ dom dom' &&?
           template_compare_types compare (E.vass na dom :: Γ) cod cod'
         else Some false
       | _,_ => neutral Γ t' u'
       end in
     match head with
     | T.tInd ind inst =>
       let* (md,id) := template_inductive Σ ind in
       if template_eta_record id then
         (* Eta expands both sides into the record's constructor, whose
            arguments walk its declared telescope: the parameters of the
            record type, then the projections of each side. *)
         let* cd := nth_error id.(E.ind_ctors) 0 in
         let projections := template_record_projections ind md.(E.ind_npars) id.(E.ind_projs) in
         template_compare_telescope (compare Γ) [] (template_constructor_telescope ind inst md cd)
           (args ++ projections t') (args ++ projections u')
       else compare_heads tt
     | T.tSort _ => compare_heads tt
     | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
     | T.tFix _ _ => compare_heads tt
     | _ => None
     end
   end.
(** Consume a raw application spine using exposed products. The argument
    list is structural; exposing each type uses the supplied head operation. *)
Fixpoint template_apply_type
 (head : E.context -> T.term -> option T.term) (Γ : E.context)
 (A : T.term) (args : list T.term) : option T.term :=
 match args with
 | [] => Some A
 | a :: args =>
   let* A' := head Γ A in
   match A' with
   | T.tProd _ _ B => template_apply_type head Γ (T.subst0 [a] B) args
   | _ => None
   end
 end.
(** One type-reading step. The supplied operations run at the smaller
    budget; their correctness premises can therefore be used independently. *)
Definition template_infer_step
 (head : E.context -> T.term -> option T.term)
 (sort_of : E.context -> T.term -> option sort)
 (infer : E.context -> T.term -> option T.term)
 (Γ : E.context) (t : T.term) : option T.term :=
 match t with
 | T.tRel k => option_map (fun d => T.lift (S k) 0 d.(B.decl_type)) (nth_error Γ k)
 | T.tSort s => Some (T.tSort (Sort.super s))
 | T.tCast _ _ A => Some A
 | T.tProd na A B =>
   let* sa := sort_of Γ A in
   let* sb := sort_of (E.vass na A :: Γ) B in
   Some (T.tSort (Sort.sort_of_product sa sb))
 | T.tLambda na A body =>
   option_map (T.tProd na A) (infer (E.vass na A :: Γ) body)
 | T.tLetIn na b A body =>
   option_map (T.subst0 [b]) (infer (E.vdef na b A :: Γ) body)
 | T.tApp f args =>
   let* A := infer Γ f in
   template_apply_type head Γ A args
 | T.tConst kn inst =>
   let* d := template_lookup Σ kn in
   match d with E.ConstantDecl cb => Some (subst_instance inst cb.(E.cst_type)) | _ => None end
 | T.tInd ind inst =>
   let* (_,id) := template_inductive Σ ind in Some (subst_instance inst id.(E.ind_type))
 | T.tConstruct ind k inst =>
   let* (md,cd) := template_constructor Σ ind k in Some (template_constructor_type ind inst md cd)
 | T.tCase ci p c _ =>
   (* A match that stores its indices is typed without reading the
      scrutinee's type. Rocq stores them only for SProp singleton
      eliminations. Otherwise a scrutinee whose head is a constructor shows
      them, and any other scrutinee is typed and its type exposed. *)
   match p.(T.pinvert) with
   | Some indices =>
     let* (md,id) := template_inductive Σ ci.(ci_ind) in
     template_motive_application ci md id p indices c
   | None =>
     let shown :=
       let* c' := head Γ c in
       let '(h,args) := AstUtils.decompose_app c' in
       match h with T.tConstruct ind k inst =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive Σ ind in
           let* cd := nth_error id.(E.ind_ctors) k in
           template_constructor_indices ind inst md cd
             (firstn ci.(ci_npar) args) (skipn ci.(ci_npar) args)
         else None
       | _ => None end in
     match shown with
     | Some indices =>
       let* (md,id) := template_inductive Σ ci.(ci_ind) in
       template_motive_application ci md id p indices c
     | None =>
       let* C := infer Γ c in let* C' := head Γ C in
       let '(head,args) := AstUtils.decompose_app C' in
       match head with T.tInd ind _ =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive Σ ind in
           template_motive_application ci md id p (skipn ci.(ci_npar) args) c
         else None
       | _ => None end
     end
   end
 | T.tProj pr c =>
   let* C := infer Γ c in let* C' := head Γ C in
   let '(head,args) := AstUtils.decompose_app C' in
   match head with T.tInd ind inst =>
     if eqb ind pr.(proj_ind) then
       let* (md,id) := template_inductive Σ ind in
       let* pd := nth_error id.(E.ind_projs) pr.(proj_arg) in
       Some (template_projection_type inst pd c (firstn pr.(proj_npars) args))
     else None
   | _ => None end
 | T.tFix ds idx | T.tCoFix ds idx => option_map B.dtype (nth_error ds idx)
 | _ => None
 end.
(** One case-reduction step exposes the recursive operations used by iota
    and the singleton guard without unfolding the mutually recursive evaluator. *)
Definition template_case_step
 (reduce : E.context -> T.term -> option T.term)
 (sort_of : E.context -> T.term -> option sort)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 (Γ : E.context) ci (p : T.predicate T.term) c brs : option T.term :=
 let t := T.tCase ci p c brs in
   let* (md,id) := template_inductive Σ ci.(ci_ind) in
   match id.(E.ind_relevance) with
   | Irrelevant =>
     match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
     | [cd],[br],IntoAny =>
       (* Singleton elimination may ignore the scrutinee only when the
          instantiated motive agrees with the branch's declared type, the
          motive at the constructor's own indices. The comparison below is
          the dependent guard, not a constructor test. The motive is
          instantiated at the indices the match stores, as Rocq's
          [CaseInvert] does, so nothing is inferred about the scrutinee.
          Neither side is beta-reduced: they are the two types the source
          rule compares. *)
       let* indices := p.(T.pinvert) in
       let* result := template_motive_application ci md id p indices c in
       let* (fields,branchType) := template_branch_application ci md id p cd 0 br.(T.bcontext) in
       let branchΓ := fields ++ Γ in
       let result := T.lift (List.length fields) 0 result in
       let* guard := template_compare_types compare branchΓ result branchType in
       if template_constructor_fields_are_proofs cd && guard then
         let projections := template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args)) (List.length fields) fields in
         let* values := template_context_values fields (List.rev projections) in
         let reduct := T.subst0 values br.(T.bbody) in
         if eqb_template_term reduct t then Some t else reduce Γ reduct
       else Some t
     | _,_,_ => Some t
     end
   | Relevant =>
     let* c' := reduce Γ c in
     let '(head,args) := AstUtils.decompose_app c' in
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
     | T.tCoFix _ _ => None (* Excluded by the fork's case typing conditions. *)
     | _ => Some (T.tCase ci p c' brs)
     end
   end.
(** The budget bounds recursive calls, not term size. A reduction may grow
    syntax; exhaustion is reported independently of the boolean verdict. *)
Fixpoint template_whnf (fuel : nat) (Γ : E.context) (t : T.term) {struct fuel} : option T.term :=
 match fuel with
 | 0 => None
 | S n =>
   let compare := template_compare_with n (template_compare_worker n) in
 match t with
 | T.tCast t _ _ => template_whnf n Γ t
 | T.tLetIn _ b _ body => template_whnf n Γ (T.subst0 [b] body)
 | T.tRel k =>
   match nth_error Γ k with
   | Some d => match d.(B.decl_body) with
     | Some body => template_whnf n Γ (T.lift (S k) 0 body)
     | None => Some t end
   | None => None end
 | T.tConst kn inst =>
   let* d := template_lookup Σ kn in
   match d with
   | E.ConstantDecl cb => match cb.(E.cst_body) with
     | Some body => template_whnf n Γ (subst_instance inst body)
     | None => Some t end
   | _ => None end
 | T.tApp f args =>
   let* f' := template_whnf n Γ f in
   let '(f',prefix) := AstUtils.decompose_app f' in
   let args := prefix ++ args in
   match f',args with
   | T.tLambda _ _ body,a::rest => template_whnf n Γ (T.mkApps (T.subst0 [a] body) rest)
   | T.tFix ds idx,_ =>
     let* (rarg,body) := template_unfold false ds idx in
     match nth_error args rarg with
     | None => Some (T.mkApps f' args)
     | Some arg =>
       let* relevance := template_fix_relevance ds idx in
       match relevance with
       | Irrelevant => Some (T.mkApps f' args)
       | Relevant =>
         let* arg' := template_whnf n Γ arg in
         let '(head,_) := AstUtils.decompose_app arg' in
         let args' := firstn rarg args ++ arg' :: skipn (S rarg) args in
         match head with
         | T.tConstruct _ _ _ => template_whnf n Γ (T.mkApps body args')
         | _ => Some (T.mkApps f' args') end
       end
     end
   | _,_ => Some (T.mkApps f' args)
   end
 | T.tCase ci p c brs =>
   template_case_step (template_whnf n) (template_sort n) compare Γ ci p c brs
 | T.tProj pr c =>
   let* c' := template_whnf n Γ c in
   let '(head,args) := AstUtils.decompose_app c' in
   match head with
   | T.tConstruct ind _ _ =>
     if eqb ind pr.(proj_ind) then
       let* field := nth_error args (pr.(proj_npars) + pr.(proj_arg)) in template_whnf n Γ field
     else None
   | T.tCoFix ds idx =>
     let* (_,body) := template_unfold true ds idx in
     template_whnf n Γ (T.tProj pr (T.mkApps body args))
   | _ => Some (T.tProj pr c') end
 | _ => Some t
 end
 end
with template_infer (fuel : nat) (Γ : E.context) (t : T.term) {struct fuel} : option T.term :=
 match fuel with
 | 0 => None
 | S n => template_infer_step (template_whnf n) (template_sort n) (template_infer n) Γ t
 end
with template_sort (fuel : nat) (Γ : E.context) (A : T.term) {struct fuel} : option sort :=
 match fuel with
 | 0 => None
 | S n =>
   let* sortType := template_infer n Γ A in
          let* sortHead := template_whnf n Γ sortType in
          match sortHead with T.tSort s => Some s | _ => None end
 end
with template_compare_worker (fuel : nat) (Γ : E.context) (A : T.term) (s : sort)
 (t u : T.term) {struct fuel} : option bool :=
 match fuel with
 | 0 => None
 | S n => template_compare_step (template_whnf n)
     (template_compare_with n (template_compare_worker n)) (template_compare_neutral n) Γ A s t u
 end
with template_compare_neutral (fuel : nat) (Γ : E.context) (t u : T.term) {struct fuel} : option bool :=
 if template_syntax_equal fuel t u then Some true else
 match fuel with
 | 0 => None
 | S n =>
   let compare := template_compare_with n (template_compare_worker n) in
   let compare_typed := template_compare_typed n (template_infer n) (template_sort n) compare in
   match t,u with
   | T.tRel k,T.tRel l => Some (Nat.eqb k l)
   | T.tConst c inst,T.tConst c' inst' =>
     if eqb c c' then universes.(template_instance_compare) inst inst' else Some false
   | T.tInd i inst,T.tInd j inst' =>
     if eqb i j then universes.(template_instance_compare) inst inst' else Some false
   | T.tConstruct i k inst,T.tConstruct j l inst' =>
     if eqb i j && Nat.eqb k l then universes.(template_instance_compare) inst inst' else Some false
   | T.tApp f xs,T.tApp g ys =>
     template_compare_neutral n Γ f g &&?
     (let* ftype := template_infer n Γ f in
      let fix arguments ftype xs ys := match xs,ys with
       | [],[] => Some true
       | x::xs,y::ys =>
         let* ty := template_whnf n Γ ftype in
         match ty with T.tProd na dom cod =>
           compare Γ dom (template_relevance_sort na.(binder_relevance)) x y &&?
           arguments (T.subst0 [x] cod) xs ys
         | _ => None end
       | _,_ => Some false end in arguments ftype xs ys)
   | T.tProj pr c,T.tProj pr' c' =>
     if eqb pr pr' then template_compare_neutral n Γ c c' else Some false
   | T.tCase ci p c brs,T.tCase ci' p' c' brs' =>
     if eqb ci ci' then
       let* (md,id) := template_inductive Σ ci.(ci_ind) in
       match p.(T.pinvert),p'.(T.pinvert) with
       | Some indices,Some indices' =>
         (* Stored indices give every component its declared type: the
            arguments walk the inductive's telescope, the scrutinees inhabit
            the left node, the return types are types and each branch body
            inhabits its branch's motive application. Nothing is inferred. *)
         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         template_compare_telescope (compare Γ) []
           (template_inductive_telescope p.(T.puinst) md id)
           (p.(T.pparams) ++ indices) (p'.(T.pparams) ++ indices') &&?
         compare Γ (T.mkApps (T.tInd ci.(ci_ind) p.(T.puinst)) (p.(T.pparams) ++ indices))
           (subst_instance p.(T.puinst) id.(E.ind_sort)) c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          template_compare_types compare (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => Some true
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,result) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
               x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => Some false end in branches 0 brs brs'))
       | _,_ =>
       (* Rocq stores the indices only for an inverted match, so a quoted
          ordinary match has none; its components are compared at inferred
          types. A translated match always stores them. *)
         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         template_compare_list (compare_typed Γ) p.(T.pparams) p'.(T.pparams) &&?
         compare_typed Γ c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          compare_typed (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => Some true
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,_) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare_typed (fields ++ Γ) x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => Some false end in branches 0 brs brs'))
       end
     else Some false
   | T.tFix ds k,T.tFix es l | T.tCoFix ds k,T.tCoFix es l =>
     if Nat.eqb k l then template_compare_recursive_block compare Γ ds es
     else Some false
   | T.tLambda _ _ _,_ | _,T.tLambda _ _ _
   | T.tCast _ _ _,_ | _,T.tCast _ _ _
   | T.tLetIn _ _ _ _,_ | _,T.tLetIn _ _ _ _
   | T.tEvar _ _,_ | _,T.tEvar _ _
   | T.tVar _,_ | _,T.tVar _
   | T.tInt _,_ | _,T.tInt _ | T.tFloat _,_ | _,T.tFloat _
   | T.tString _,_ | _,T.tString _ | T.tArray _ _ _ _,_ | _,T.tArray _ _ _ _ => None
   | _,_ => Some false
   end
 end.
Lemma template_infer_next n Γ t :
 template_infer (S n) Γ t =
 template_infer_step (template_whnf n) (template_sort n) (template_infer n) Γ t.
Proof. reflexivity. Qed.
Lemma template_compare_worker_step n Γ A s t u :
 template_compare_worker (S n) Γ A s t u =
 template_compare_step (template_whnf n)
   (template_compare_with n (template_compare_worker n)) (template_compare_neutral n) Γ A s t u.
Proof. reflexivity. Qed.
Lemma template_compare_type_sort_irrelevant fuel Γ s r A B :
 template_compare_with fuel (template_compare_worker fuel) Γ (T.tSort s) (Sort.super s) A B =
 template_compare_with fuel (template_compare_worker fuel) Γ (T.tSort r) (Sort.super r) A B.
Proof.
 unfold template_compare_with.
 destruct (template_syntax_equal fuel A B); [reflexivity|].
 assert (super_relevant : forall u, Sort.is_sprop (Sort.super u) = false) by (intros []; reflexivity).
 rw !super_relevant. destruct fuel as [|[|fuel]]; [reflexivity|reflexivity|].
 rw !template_compare_worker_step. reflexivity.
Qed.
(** The comparison reads its sort only to decide proof irrelevance, and
    passes it to the comparison of an eta expansion. Two sorts that agree on
    that decision give the same comparison. *)
Lemma template_compare_relevance_only fuel Γ A s r t u :
 Sort.is_sprop s = Sort.is_sprop r ->
 template_compare_with fuel (template_compare_worker fuel) Γ A s t u =
 template_compare_with fuel (template_compare_worker fuel) Γ A r t u.
Proof.
 induction fuel as [|n ih] in Γ, A, s, r, t, u |- *; intro same; unfold template_compare_with; rw same.
 all: destruct (template_syntax_equal _ t u); [reflexivity|].
 all: destruct (Sort.is_sprop r) eqn:relevance; [reflexivity|].
 - reflexivity.
 - rw !template_compare_worker_step. unfold template_compare_step.
   destruct (template_whnf n Γ A) as [A'|]; [|reflexivity].
   destruct A'; try reflexivity. apply ih; congruence.
Qed.
Lemma template_compare_types_at_sort fuel Γ s A B :
 template_compare_types (template_compare_with fuel (template_compare_worker fuel)) Γ A B =
 template_compare_with fuel (template_compare_worker fuel) Γ (T.tSort s) (Sort.super s) A B.
Proof. apply template_compare_type_sort_irrelevant. Qed.
Definition template_compare fuel Γ A s t u : option bool :=
 template_compare_with fuel (template_compare_worker fuel) Γ A s t u.
End Algorithm.

