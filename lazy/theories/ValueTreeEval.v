(* Distributed under the terms of the MIT license. *)
(** * ValueTreeEval.v — the direct-style evaluator (WP-U8perf, RESULTS-urp-nofuel.md §Fix item 1)

    The evaluator block of [ILLazyTree.kev_body] (eleven functions; E2-il2's [geval_d], a global slot's run, is a wrapper of [eval_d]) in
    direct style: a Bove–Capretta mutual fixpoint, structural on the
    accessibility of the call order [partial_lt f] at the machine's calls
    [Ckev F mr gr kd c] (a hook call [Ckhook kd q] is below its caller in
    the same order), whose results carry their graph:
    [eval_d F mr gr kd G t env args acc : {v | graph f (Ckev F mr gr kd
    (Eeval G t env args)) v}], and the ten companions.  The hooks are a
    parameter [hk_d] (any function answering a hook call with its graph
    given its accessibility); ARCH-B makes the block mutual with the
    driver's ([ValueDriverDirect]), whose guard and weak head are the
    hooks' bodies (ARCH-PLAN §7 (vi)).  Packet M: the one direct form (the
    former [ValueTreeKEval]'s, with T1/T2; the engines run it at [gr_none]
    and no hook data, where it calls no hook).  The text is [ILLazyMachine]'s / [ev_body]'s,
    clause for clause, with every nested call a call of the corresponding
    function on [Acc_inv acc _] and every deferred call ([mkthunk]) a
    [Thunk.delay] of the call; the proof obligations (call order,
    graph) are discharged by one tactic that walks [ev_body]'s tree
    along the branch equations and the sub-results' graphs.

    [f] is any body whose [Ckev] clauses are [kev_body] ([kev_agrees f],
    U7e's [ebody]); it occurs in types only and is erased by extraction
    ([Extraction Implicit]).  Extracted, the block is [ILLazyMachine.eval0]
    shaped: eleven mutually recursive OCaml functions, arguments in
    registers, no fuel, no call node, no continuation; [Acc] and [sig]
    are erased.  The graph property makes the verdict transfer the
    existing one: [PartialLazy.computational_pfix_fast] answers the
    [Ckev] calls with [ev_d] and its graph lemma is
    [computational_pfix]'s ([ValueTreeEngine]). *)
From Stdlib Require Import List Arith PArith Program Extraction Wellfounded.Inverse_Image.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine ILLazyTree.
From MetaRocq.Lazy Require Import PartialLazy.
From MetaRocq.Lazy Require ValueCall.
Import ListNotations.

Import ValueCall (evcall, Eeval, Eevargs, Eevfields, Emkthunk, Emkthunks, Ebind_ctx, Eapply, Egrab,
  Ebind_nest, Eenter_fix, Egrabrec, Egeval, evresult, ecall, Ckev, Ckhook, hkdesc, hkcall, hkresult, HKguard, HKwhnf, eresult).

Open Scope bool_scope.

(** [inspect x]: [x] with the equation [y = x] as a pattern variable (the
    branch condition of the obligations); erased by extraction ([insp] is
    a singleton, [inspect] is inlined). *)
Inductive insp {A : Type} (x : A) : Type := Insp (y : A) (e : y = x).
Arguments Insp {A x}.
Definition inspect {A : Type} (x : A) : insp x := Insp x eq_refl.
Extraction Inline inspect.

(** [grabrec]'s test on the recursive argument (a definition, so that
    Program leaves its [match] alone; unfolded by the obligation tactic). *)
Definition rarg_ctor (all : list tvalue) (r : nat) : bool :=
  match nth_error all r with Some a => tis_ctor a | None => false end.

Section Direct.
Variable f : forall c : ecall, lorec ecall eresult (eresult c).
Hypothesis hf : kev_agrees f.

(** The hooks in direct style: any function answering a hook call with its
    graph, given the call's accessibility in the call order (ARCH-B: the
    driver's guard and weak head, one mutual block with this one, as
    ARCH-PLAN §7 (vi)).  A parameter of every function of the block (as
    [F] and [mr], WP-U8drv), not a section variable: the extracted block
    stays a top-level [let rec] (packet M). *)
Definition hkd_t : Type := forall (kd : option hkdesc) (q : hkcall), Acc (partial_lt f) (Ckhook kd q) ->
  {v : hkresult q | graph f (Ckhook kd q) v}.
(** The call order and the graph, on evaluator calls.  WP-U8drv: the flags
    [F] and readings [mr] are parameters of every function of the block
    (not section variables), so that the extracted block is a top-level
    [let rec] and an entry call allocates no closures for it. *)
Definition Gev (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (c : evcall) (v : evresult c) : Prop :=
  graph f (Ckev F mr gr kd c) v.

(** The obligations: the call order / [Gev c v] by walking [kev_body c]. *)
Ltac hd t := lazymatch t with ?g _ => hd g | _ => t end.
Ltac ctor_term t := let h := hd t in is_constructor h.

(** The branch equations: substitute the variables, then orient every
    remaining equation towards its constructor side. *)
Ltac heqs :=
  subst;
  repeat match goal with
  | H : ?a = ?b |- _ =>
      ctor_term b; (tryif ctor_term a then fail else (progress (rewrite H in * )))
  | H : ?a = ?b |- _ =>
      ctor_term a; (tryif ctor_term b then fail else (progress (rewrite <- H in * )))
  end.

Lemma insp_eq {A : Type} (x y : A) (e : y = x) : Insp y e = Insp x eq_refl.
Proof. destruct e. reflexivity. Qed.

(** A wildcard branch of the code ([Insp _ _] / [_]): Program records the
    excluded patterns as disequalities; a case of the tree's [match] that
    the code excluded contradicts one. *)
Ltac kill_wild E :=
  exfalso;
  once match goal with
  | H : forall _, _ |- _ =>
      eapply H; first [ exact (insp_eq _ _ (eq_sym E)) | exact (eq_sym E) | exact E ]
  | H : _ <> _ |- _ =>
      apply H; first [ exact (insp_eq _ _ (eq_sym E)) | exact (eq_sym E) | exact E ]
  end.

Ltac walk :=
  cbv beta iota zeta; unfold kev_case_tail; heqs; cbv beta iota zeta;
  lazymatch goal with
  | |- @orec_lt _ _ _ ?a _ (o_rec _ _) =>
      tryif apply (@top_lt _ _ f a) then idtac
      else (eapply (@rec_lt _ _ f a); [once eassumption|walk])
  | |- @orec_lt _ _ _ ?a _ (o_lazy _ _ _) =>
      tryif apply (@lazy_top_lt _ _ f a) then idtac
      else (eapply (@lazy_lt _ _ f a); [once eassumption|walk])
  | |- @orec_lt _ _ _ ?a _ (o_tail _ _) => apply (@tail_top_lt _ _ f a)
  | |- @orec_graph _ _ _ ?a (o_ret _) _ => apply (@ret_graph _ _ f a)
  | |- @orec_graph _ _ _ ?a (o_tail _ _) _ => eapply (@tail_graph _ _ f a); [once eassumption|walk]
  | |- @orec_graph _ _ _ ?a (o_rec _ _) _ => eapply (@rec_graph _ _ f a); [once eassumption|walk]
  | |- @orec_graph _ _ _ ?a (o_lazy _ _ _) _ => eapply (@lazy_graph _ _ f a); [once eassumption|walk]
  end.

Ltac grab1 t :=
  let h := fresh "g" in let y := fresh "y" in
  pose proof (proj2_sig t) as h; cbv beta in h; set (y := proj1_sig t) in *; clearbody y.

Ltac grab :=
  repeat match goal with
  | |- context [proj1_sig ?t] => grab1 t
  | H : context [proj1_sig ?t] |- _ => grab1 t
  end.

Ltac ev_obl :=
  intros; repeat match goal with x := _ |- _ => subst x end; cbv beta in *;
  repeat match goal with H : Insp _ _ = _ |- _ => clear H end;
  grab;
  unfold Gev, partial_lt, graph, rarg_ctor in *;
  rewrite hf; unfold kev_body; walk.

Local Obligation Tactic := ev_obl.
Local Unset Program Cases.

Program Fixpoint eval_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (t : il) (env args : list tvalue) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Eeval G t env args)))
    {struct acc} : {v : tvalue | Gev F mr gr kd (Eeval G t env args) v} :=
  match inspect t with
  | Insp (Irel i) Hi =>
      match inspect (inth i env) with
      | Insp (Some v) Hi => apply_d hk_d F mr gr kd G v args (Acc_inv acc _)
      | Insp None Hi => Tbot
      end
  | Insp (Iatom g) Hi =>
      match inspect (gget G g) with
      | Insp (Some v) Hi => apply_d hk_d F mr gr kd G v args (Acc_inv acc _)
      | Insp None Hi =>
          match inspect (f_delta F g) with
          | Insp true Hi => Tbot
          | Insp false Hi => apply_d hk_d F mr gr kd G (Taccu (TAid g) nil) args (Acc_inv acc _)
          end
      end
  | Insp (Iprod na A B) Hi =>
      let vA := eval_d hk_d F mr gr kd G A env nil (Acc_inv acc _) in
      match inspect (is_bot vA) with
      | Insp true Hi => Tbot
      | Insp false Hi => apply_d hk_d F mr gr kd G (Tprod na vA (Tclos (Ilam na A B) env)) args (Acc_inv acc _)
      end
  | Insp (Ilam _ _ _) Hi => apply_d hk_d F mr gr kd G (Tclos t env) args (Acc_inv acc _)
  | Insp (Ilet na d A b) Hi =>
      match inspect (f_zeta F) with
      | Insp true Hi =>
          let vd := eval_d hk_d F mr gr kd G d env nil (Acc_inv acc _) in
          match inspect (is_bot vd) with
          | Insp true Hi => Tbot
          | Insp false Hi => eval_d hk_d F mr gr kd G b ((vd : tvalue) :: env) args (Acc_inv acc _)
          end
      | Insp false Hi => apply_d hk_d F mr gr kd G (Taccu (TAlet na d A b env) nil) args (Acc_inv acc _)
      end
  | Insp (Iapp f0 a) Hi =>
      match inspect (ctor_head f0) with
      | Insp (Some r) Hi =>
          let sh := mr_shape mr r in
          let np := fst sh in
          let ar := snd sh in
          match inspect (spine_len_is t np ar) with
          | Insp true Hi =>
              match inspect (evfields_d hk_d F mr gr kd G t ar env nil (Acc_inv acc _) : option (list tvalue)) with
              | Insp (Some fs) Hi => apply_d hk_d F mr gr kd G (Tblock r np t (tblock_env t ar env) fs) args (Acc_inv acc _)
              | Insp None Hi => Tbot
              end
          | Insp false Hi =>
              match inspect (evargs_d hk_d F mr gr kd G (snd (spine t)) env (Acc_inv acc _) : option (list tvalue)) with
              | Insp (Some vs) Hi => eval_d hk_d F mr gr kd G (Ictor r) env (vs ++ args) (Acc_inv acc _)
              | Insp None Hi => Tbot
              end
          end
      | Insp None Hi =>
          let va := eval_d hk_d F mr gr kd G a env nil (Acc_inv acc _) in
          match inspect (is_bot va) with
          | Insp true Hi => Tbot
          | Insp false Hi => eval_d hk_d F mr gr kd G f0 env ((va : tvalue) :: args) (Acc_inv acc _)
          end
      end
  | Insp (Ictor r) Hi =>
      match inspect (let sh := mr_shape mr r in Nat.eqb (fst sh + snd sh) 0) with
      | Insp true Hi => apply_d hk_d F mr gr kd G (Tblock r 0 t nil nil) args (Acc_inv acc _)
      | Insp false Hi => apply_d hk_d F mr gr kd G (Taccu (TActor r) nil) args (Acc_inv acc _)
      end
  | Insp (Icase ci pars pr c brs) Hi =>
      match inspect (force_val (eval_d hk_d F mr gr kd G c env nil (Acc_inv acc _))) with
      | Insp sc Hi =>
      match inspect (is_bot sc) with
      | Insp true Hi => Tbot
      | Insp false Hi =>
      match inspect (iota_br F mr ci brs sc) with
      | Insp (Some (ctx, b)) Hi =>
          let npar := ci_npar_i ci in
          match inspect sc with
          | Insp (Tblock _ np bt prho fs) Hi =>
              match inspect (Nat.leb np npar) with
              | Insp true Hi =>
                let fields := skipn (npar - np) fs in
                match inspect (has_let ctx) with
                | Insp true Hi =>
                  let pv := mkthunks_d hk_d F mr gr kd G pars env (Acc_inv acc _) in
                  let bs := bind_ctx_d hk_d F mr gr kd G (used_mask ctx (fvs 0 b)) pv ctx (List.rev fields) (Acc_inv acc _) in
                  eval_d hk_d F mr gr kd G b ((bs : list tvalue) ++ env) args (Acc_inv acc _)
                | Insp false Hi => eval_d hk_d F mr gr kd G b (List.rev_append fields env) args (Acc_inv acc _)
                end
              | Insp false Hi =>
                match inspect (mkthunks_d hk_d F mr gr kd G (skipn npar (tblock_pars np bt)) prho (Acc_inv acc _) : list tvalue) with
                | Insp ths Hi =>
                let fields := ths ++ fs in
                match inspect (has_let ctx) with
                | Insp true Hi =>
                  let pv := mkthunks_d hk_d F mr gr kd G pars env (Acc_inv acc _) in
                  let bs := bind_ctx_d hk_d F mr gr kd G (used_mask ctx (fvs 0 b)) pv ctx (List.rev fields) (Acc_inv acc _) in
                  eval_d hk_d F mr gr kd G b ((bs : list tvalue) ++ env) args (Acc_inv acc _)
                | Insp false Hi => eval_d hk_d F mr gr kd G b (List.rev_append fields env) args (Acc_inv acc _)
                end
                end
              end
          | Insp (Taccu _ cargs) Hi =>
              let fields := skipn npar cargs in
              match inspect (has_let ctx) with
              | Insp true Hi =>
                let pv := mkthunks_d hk_d F mr gr kd G pars env (Acc_inv acc _) in
                let bs := bind_ctx_d hk_d F mr gr kd G (used_mask ctx (fvs 0 b)) pv ctx (List.rev fields) (Acc_inv acc _) in
                eval_d hk_d F mr gr kd G b ((bs : list tvalue) ++ env) args (Acc_inv acc _)
              | Insp false Hi => eval_d hk_d F mr gr kd G b (List.rev_append fields env) args (Acc_inv acc _)
              end
          | Insp (Tclos _ _ | Tpap _ _ _ | Tfix _ _ _ | Tthunk _ _ | Tprod _ _ _ | Tbot) Hor =>
              match inspect (has_let ctx) with
              | Insp true Hi =>
                let pv := mkthunks_d hk_d F mr gr kd G pars env (Acc_inv acc _) in
                let bs := bind_ctx_d hk_d F mr gr kd G (used_mask ctx (fvs 0 b)) pv ctx (List.rev nil) (Acc_inv acc _) in
                eval_d hk_d F mr gr kd G b ((bs : list tvalue) ++ env) args (Acc_inv acc _)
              | Insp false Hi => eval_d hk_d F mr gr kd G b (List.rev_append nil env) args (Acc_inv acc _)
              end
          end
      | Insp None Hi =>
          (* T1 ([FCaseInvert]) *)
          match inspect (sing_fires F gr ci brs) with
          | Insp (Some (nidx, b)) Hi =>
              match inspect nidx with
              | Insp O Hi => eval_d hk_d F mr gr kd G b env args (Acc_inv acc _)
              | Insp (S _) Hi =>
                  match inspect (hk_d kd (HKguard G ci pars pr sc brs env) (Acc_inv acc _) : option bool) with
                  | Insp (Some true) Hi => eval_d hk_d F mr gr kd G b env args (Acc_inv acc _)
                  | Insp (Some false) Hi =>
                      apply_d hk_d F mr gr kd G (Taccu (TAswitch ci pars pr sc brs env) nil) args (Acc_inv acc _)
                  | Insp None Hi => Tbot
                  end
              end
          | Insp None Hi => apply_d hk_d F mr gr kd G (Taccu (TAswitch ci pars pr sc brs env) nil) args (Acc_inv acc _)
          end
      end
      end
      end
  | Insp (Iproj p c) Hi =>
      match inspect (force_val (eval_d hk_d F mr gr kd G c env nil (Acc_inv acc _))) with
      | Insp sc Hi =>
      match inspect (is_bot sc) with
      | Insp true Hi => Tbot
      | Insp false Hi =>
      match inspect (proj_fires F mr p sc) with
      | Insp true Hi =>
        let i := pr_npars (ILLazyMachine.trd mr) p + pr_arg (ILLazyMachine.trd mr) p in
        match inspect sc with
        | Insp (Tblock _ np bt prho fs) Hi =>
            match inspect (Nat.ltb i np) with
            | Insp true Hi =>
              match inspect (nth_error (tblock_pars np bt) i) with
              | Insp (Some q) Hi => apply_d hk_d F mr gr kd G (mkthunk_d hk_d F mr gr kd G q prho (Acc_inv acc _)) args (Acc_inv acc _)
              | Insp None Hi => apply_d hk_d F mr gr kd G (Taccu (TAproj p sc) nil) args (Acc_inv acc _)
              end
            | Insp false Hi =>
              match inspect (nth_error fs (i - np)) with
              | Insp (Some a) Hi => apply_d hk_d F mr gr kd G a args (Acc_inv acc _)
              | Insp None Hi => apply_d hk_d F mr gr kd G (Taccu (TAproj p sc) nil) args (Acc_inv acc _)
              end
            end
        | Insp (Taccu _ cargs) Hi =>
            match inspect (nth_error cargs i) with
            | Insp (Some a) Hi => apply_d hk_d F mr gr kd G a args (Acc_inv acc _)
            | Insp None Hi => apply_d hk_d F mr gr kd G (Taccu (TAproj p sc) nil) args (Acc_inv acc _)
            end
        | Insp (Tclos _ _ | Tpap _ _ _ | Tfix _ _ _ | Tthunk _ _ | Tprod _ _ _ | Tbot) Hor =>
            apply_d hk_d F mr gr kd G (Taccu (TAproj p sc) nil) args (Acc_inv acc _)
        end
      | Insp false Hi => apply_d hk_d F mr gr kd G (Taccu (TAproj p sc) nil) args (Acc_inv acc _)
      end
      end
      end
  | Insp (Ifix mfix i) Hi => apply_d hk_d F mr gr kd G (Tfix mfix env i) args (Acc_inv acc _)
  | Insp (Ithunk p) Hi => apply_d hk_d F mr gr kd G (mkthunk_d hk_d F mr gr kd G p env (Acc_inv acc _)) args (Acc_inv acc _)
  | Insp (Iforce p) Hi => apply_d hk_d F mr gr kd G (force_val (eval_d hk_d F mr gr kd G p env nil (Acc_inv acc _))) args (Acc_inv acc _)
  end

with evargs_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (l : list il) (env : list tvalue) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Eevargs G l env)))
    {struct acc} : {o : option (list tvalue) | Gev F mr gr kd (Eevargs G l env) o} :=
  match inspect l with
  | Insp nil Hi => Some nil
  | Insp (a :: l') Hi =>
      let v := eval_d hk_d F mr gr kd G a env nil (Acc_inv acc _) in
      match inspect (is_bot v) with
      | Insp true Hi => None
      | Insp false Hi =>
        match inspect (evargs_d hk_d F mr gr kd G l' env (Acc_inv acc _) : option (list tvalue)) with
        | Insp (Some vs) Hi => Some ((v : tvalue) :: vs)
        | Insp None Hi => None
        end
      end
  end

with evfields_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (t : il) (k : nat) (env acc0 : list tvalue) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Eevfields G t k env acc0)))
    {struct acc} : {o : option (list tvalue) | Gev F mr gr kd (Eevfields G t k env acc0) o} :=
  match inspect k with
  | Insp O Hi => Some acc0
  | Insp (S k') Hi =>
      match inspect t with
      | Insp (Iapp f0 a) Hi =>
          let v := eval_d hk_d F mr gr kd G a env nil (Acc_inv acc _) in
          match inspect (is_bot v) with
          | Insp true Hi => None
          | Insp false Hi => evfields_d hk_d F mr gr kd G f0 k' env ((v : tvalue) :: acc0) (Acc_inv acc _)
          end
      | Insp (Irel _ | Iatom _ | Iprod _ _ _ | Ilam _ _ _ | Ilet _ _ _ _ | Ictor _ | Icase _ _ _ _ _ | Iproj _ _ | Ifix _ _ | Ithunk _ | Iforce _) Hor => None
      end
  end

with mkthunk_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (p : il) (e : list tvalue) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Emkthunk G p e)))
    {struct acc} : {v : tvalue | Gev F mr gr kd (Emkthunk G p e) v} :=
  Tthunk (None, p, e) (Thunk.delay (fun _ => force_val (eval_d hk_d F mr gr kd G p e nil (Acc_inv acc _))))

with mkthunks_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (ps : list il) (e : list tvalue) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Emkthunks G ps e)))
    {struct acc} : {l : list tvalue | Gev F mr gr kd (Emkthunks G ps e) l} :=
  match inspect ps with
  | Insp nil Hi => nil
  | Insp (p :: ps') Hi =>
      match inspect (mkthunk_d hk_d F mr gr kd G p e (Acc_inv acc _) : tvalue) with
      | Insp th Hi => th :: (mkthunks_d hk_d F mr gr kd G ps' e (Acc_inv acc _) : list tvalue)
      end
  end

with bind_ctx_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (mask : list bool) (parv : list tvalue) (cx : list (aname * option il))
    (rf : list tvalue) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Ebind_ctx G mask parv cx rf)))
    {struct acc} : {l : list tvalue | Gev F mr gr kd (Ebind_ctx G mask parv cx rf) l} :=
  match inspect cx with
  | Insp nil Hi => nil
  | Insp ((_, Some bd) :: cx') Hi =>
      let s := bind_ctx_d hk_d F mr gr kd G (tl mask) parv cx' rf (Acc_inv acc _) in
      match inspect (hd false mask) with
      | Insp true Hi => (mkthunk_d hk_d F mr gr kd G bd (s ++ List.rev parv) (Acc_inv acc _) : tvalue) :: (s : list tvalue)
      | Insp false Hi => botthunk bd (s ++ List.rev parv) :: (s : list tvalue)
      end
  | Insp ((_, None) :: cx') Hi =>
      match inspect rf with
      | Insp (a :: rf') Hi => a :: (bind_ctx_d hk_d F mr gr kd G (tl mask) parv cx' rf' (Acc_inv acc _) : list tvalue)
      | Insp nil Hi => nil
      end
  end

with apply_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (v : tvalue) (args : list tvalue) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Eapply G v args)))
    {struct acc} : {w : tvalue | Gev F mr gr kd (Eapply G v args) w} :=
  match inspect args with
  | Insp nil Hi => v
  | Insp (_ :: _) Hi =>
    match inspect v with
    | Insp (Tthunk _ th) Hi => apply_d hk_d F mr gr kd G (Thunk.force th) args (Acc_inv acc _)
    | Insp (Tclos t rho) Hi => grab_d hk_d F mr gr kd G v t rho args false (Acc_inv acc _)
    | Insp (Tfix mfix rho i) Hi => enter_fix_d hk_d F mr gr kd G v mfix rho i args false (Acc_inv acc _)
    | Insp (Tpap f0 pargs skip) Hi =>
        match inspect f0 with
        | Insp (Tclos t rho) Hi =>
            match inspect skip with
            | Insp true Hi => eval_d hk_d F mr gr kd G (tnest_body t) rho (pargs ++ args) (Acc_inv acc _)
            | Insp false Hi => grab_d hk_d F mr gr kd G f0 t rho (pargs ++ args) false (Acc_inv acc _)
            end
        | Insp (Tfix mfix rho i) Hi => enter_fix_d hk_d F mr gr kd G f0 mfix rho i (pargs ++ args) skip (Acc_inv acc _)
        | Insp (Tpap _ _ _ | Tthunk _ _ | Tblock _ _ _ _ _ | Tprod _ _ _ | Taccu _ _ | Tbot) Hor => Tbot
        end
    | Insp (Tblock r np bt prho fs) Hi =>
        Taccu (TActor r) ((mkthunks_d hk_d F mr gr kd G (tblock_pars np bt) prho (Acc_inv acc _) : list tvalue) ++ fs ++ args)
    | Insp (Tprod _ _ _) Hi => Taccu (TAapp v) args
    | Insp (Taccu a old) Hi =>
        (* T2 ([quot_reduce_rec]) *)
        match inspect (quot_pos gr a) with
        | Insp (Some p) Hi =>
            match inspect (nth_error (old ++ args) p) with
            | Insp (Some node) Hi =>
                match inspect (nth_error (old ++ args) 3) with
                | Insp (Some fn) Hi =>
                    match inspect (hk_d kd (HKwhnf G node) (Acc_inv acc _) : option tvalue) with
                    | Insp (Some w) Hi =>
                        match inspect (quot_mk_arg gr w) with
                        | Insp (Some m3) Hi => apply_d hk_d F mr gr kd G fn (m3 :: skipn (S p) (old ++ args)) (Acc_inv acc _)
                        | Insp None Hi => Taccu a (old ++ args)
                        end
                    | Insp None Hi => Tbot
                    end
                | Insp None Hi => Taccu a (old ++ args)
                end
            | Insp None Hi => Taccu a (old ++ args)
            end
        | Insp None Hi => Taccu a (old ++ args)
        end
    | Insp Tbot Hi => Tbot
    end
  end

with grab_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (fn : tvalue) (t : il) (rho all : list tvalue) (skip : bool)
    (acc : Acc (partial_lt f) (Ckev F mr gr kd (Egrab G fn t rho all skip)))
    {struct acc} : {w : tvalue | Gev F mr gr kd (Egrab G fn t rho all skip) w} :=
  match inspect t with
  | Insp (Ilam _ _ _) Hi =>
      match inspect (f_beta F) with
      | Insp true Hi => bind_nest_d hk_d F mr gr kd G fn t rho all all skip (Acc_inv acc _)
      | Insp false Hi => Taccu (TAclos fn) all
      end
  | Insp (Irel _ | Iatom _ | Iprod _ _ _ | Ilet _ _ _ _ | Iapp _ _ | Ictor _ | Icase _ _ _ _ _ | Iproj _ _ | Ifix _ _ | Ithunk _ | Iforce _) Hor => eval_d hk_d F mr gr kd G t rho all (Acc_inv acc _)
  end

with bind_nest_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (fn : tvalue) (t : il) (env rest all : list tvalue) (skip : bool)
    (acc : Acc (partial_lt f) (Ckev F mr gr kd (Ebind_nest G fn t env rest all skip)))
    {struct acc} : {w : tvalue | Gev F mr gr kd (Ebind_nest G fn t env rest all skip) w} :=
  match inspect t with
  | Insp (Ilam _ _ b) Hi =>
      match inspect rest with
      | Insp (a :: rest') Hi => bind_nest_d hk_d F mr gr kd G fn b (a :: env) rest' all skip (Acc_inv acc _)
      | Insp nil Hi => Tpap fn all skip
      end
  | Insp (Irel _ | Iatom _ | Iprod _ _ _ | Ilet _ _ _ _ | Iapp _ _ | Ictor _ | Icase _ _ _ _ _ | Iproj _ _ | Ifix _ _ | Ithunk _ | Iforce _) Hor => eval_d hk_d F mr gr kd G t env rest (Acc_inv acc _)
  end

with enter_fix_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (fn : tvalue) (mfix : list (aname * il * nat * il)) (rho : list tvalue)
    (i : nat) (all : list tvalue) (skip : bool) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Eenter_fix G fn mfix rho i all skip)))
    {struct acc} : {w : tvalue | Gev F mr gr kd (Eenter_fix G fn mfix rho i all skip) w} :=
  match inspect (nth_error mfix i) with
  | Insp None Hi => Tbot
  | Insp (Some d) Hi =>
      match inspect skip with
      | Insp true Hi => grab_d hk_d F mr gr kd G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true (Acc_inv acc _)
      | Insp false Hi =>
        let r := fd_rarg d in
        match inspect (f_fix F && fd_rel_ok d && Nat.ltb r (length all)) with
        | Insp true Hi =>
          match inspect (nth_error all r) with
          | Insp (Some (Tthunk _ th)) Hi =>
              let w := Thunk.force th in
              match inspect (is_bot w) with
              | Insp true Hi => Tbot
              | Insp false Hi => grabrec_d hk_d F mr gr kd G fn d (tfix_env_from mfix rho (length mfix)) (treplace r w all) (Acc_inv acc _)
              end
          | Insp (Some (Tclos _ _ | Tpap _ _ _ | Tfix _ _ _ | Tblock _ _ _ _ _ | Tprod _ _ _ | Taccu _ _ | Tbot)) Hor =>
              grabrec_d hk_d F mr gr kd G fn d (tfix_env_from mfix rho (length mfix)) all (Acc_inv acc _)
          | Insp None Hi => Tbot
          end
        | Insp false Hi => grabrec_d hk_d F mr gr kd G fn d (tfix_env_from mfix rho (length mfix)) all (Acc_inv acc _)
        end
      end
  end

with grabrec_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab) (fn : tvalue) (d : aname * il * nat * il) (rho all : list tvalue)
    (acc : Acc (partial_lt f) (Ckev F mr gr kd (Egrabrec G fn d rho all)))
    {struct acc} : {w : tvalue | Gev F mr gr kd (Egrabrec G fn d rho all) w} :=
  let r := fd_rarg d in
  let t := fd_body d in
  match inspect (f_fix F && fd_rel_ok d && Nat.ltb r (length all) && rarg_ctor all r) with
  | Insp true Hi =>
    match inspect (f_beta F || Nat.eqb (tnest_arity t) 0) with
    | Insp true Hi => grab_d hk_d F mr gr kd G fn t rho all true (Acc_inv acc _)
    | Insp false Hi => Taccu (TAclos (Tclos t rho)) all
    end
  | Insp false Hi =>
    match inspect (Nat.leb (length all) r) with
    | Insp true Hi => Tpap fn all false
    | Insp false Hi =>
      match inspect (nth_error all r) with
      | Insp (Some recarg) Hi => Taccu (TAfix recarg (Tpap fn (firstn r all) true)) (skipn (S r) all)
      | Insp None Hi => Tbot
      end
    end
  end.

(** E2-il2: a global slot's run, [Egeval G gcode g]: the tail call of
    [eval_d] on the slot's code, read here (when the slot is forced). *)
Program Definition geval_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (G : gtab)
    (gcode : gidx -> il) (g : gidx) (acc : Acc (partial_lt f) (Ckev F mr gr kd (Egeval G gcode g)))
    : {v : tvalue | Gev F mr gr kd (Egeval G gcode g) v} :=
  eval_d hk_d F mr gr kd G (gcode g) nil nil (Acc_inv acc _).

(** The block's entry: the function of the call. *)
Definition ev_d (hk_d : hkd_t) (F : flags) (mr : mreadings) (gr : grules) (kd : option hkdesc) (c : evcall) :
    Acc (partial_lt f) (Ckev F mr gr kd c) -> {v : evresult c | Gev F mr gr kd c v} :=
  match c return Acc (partial_lt f) (Ckev F mr gr kd c) -> {v : evresult c | Gev F mr gr kd c v} with
  | Eeval G t env args => eval_d hk_d F mr gr kd G t env args
  | Eevargs G l env => evargs_d hk_d F mr gr kd G l env
  | Eevfields G t k env acc0 => evfields_d hk_d F mr gr kd G t k env acc0
  | Emkthunk G p e => mkthunk_d hk_d F mr gr kd G p e
  | Emkthunks G ps e => mkthunks_d hk_d F mr gr kd G ps e
  | Ebind_ctx G mask parv cx rf => bind_ctx_d hk_d F mr gr kd G mask parv cx rf
  | Eapply G v args => apply_d hk_d F mr gr kd G v args
  | Egrab G fn t rho all skip => grab_d hk_d F mr gr kd G fn t rho all skip
  | Ebind_nest G fn t env rest all skip => bind_nest_d hk_d F mr gr kd G fn t env rest all skip
  | Eenter_fix G fn mfix rho i all skip => enter_fix_d hk_d F mr gr kd G fn mfix rho i all skip
  | Egrabrec G fn d rho all => grabrec_d hk_d F mr gr kd G fn d rho all
  | Egeval G gcode g => geval_d hk_d F mr gr kd G gcode g
  end.

End Direct.

Extraction Implicit eval_d [f]. Extraction Implicit evargs_d [f]. Extraction Implicit evfields_d [f].
Extraction Implicit mkthunk_d [f]. Extraction Implicit mkthunks_d [f]. Extraction Implicit bind_ctx_d [f].
Extraction Implicit apply_d [f]. Extraction Implicit grab_d [f]. Extraction Implicit bind_nest_d [f].
Extraction Implicit enter_fix_d [f]. Extraction Implicit grabrec_d [f]. Extraction Implicit geval_d [f]. Extraction Implicit ev_d [f].
