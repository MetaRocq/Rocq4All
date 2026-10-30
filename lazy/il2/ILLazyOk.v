(* Distributed under the terms of the MIT license. *)
(** * ILLazyOk.v — deep fuel adequacy of the fuelled evaluator (WP-U7f2)

    [ok_eval F mr n G t env args] (and its ten companions, one per
    function of [ILLazyMachine]'s evaluator block): the run of
    [eval F mr n G t env args] reaches fuel [0] in none of its calls, the
    suspended calls included (a suspension [mkthunk (S n) G p e] counts
    the run of [eval n G p e nil] as one of its calls, forced or not).
    Each clause is the fuelled function's clause with every nested call
    replaced by its [ok_*] at the inner fuel, the intermediate values
    computed by the fuelled functions; fuel [0] is [False] for every
    function, also for the clauses that read no fuel (they are calls of
    the fuel-free body, [ILLazyTree.ev_body], which counts them).

    This is the fuelled reading of [PartialLazyFuel.ok] on the evaluator's
    calls ([ILLazyTermOk.ok_depth_ev]): it is what (D1) turns into
    [PartialLazy.domain].

    [bind_ctx] issues a suspension only at the let binders its mask marks
    as reached ([used_mask], WP-U7f2b); the others are bot-thunks, no
    call.

    ARCH-A (packet M merged the former [ILKOk] copy): a hook call counts
    as one call whose adequacy is the hooks' own ([hok : hooks_ok]: in the
    tree form, [PartialLazyFuel]'s [ok] of the hook call [Ckhook kd q] at
    the same depth, [ILLazyTermOk]); the clauses of T1/T2 are the
    machine's. *)

From Stdlib Require Import List.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine ILLazyTermBase.
From IL2 Require ILLazySound.
Import ListNotations.

(** The adequacy of the hook calls at a fuel. *)
Record hooks_ok : Type := mkhooks_ok {
  hok_guard : nat -> gtab -> cinfo -> list il -> il -> tvalue -> list ibranch -> list tvalue -> Prop;
  hok_whnf  : nat -> gtab -> tvalue -> Prop
}.

Section KOk.
Variable F : flags.
Variable mr : mreadings.
Variable gr : grules.
Variable hk : hooks.
Variable hok : hooks_ok.

Fixpoint ok_eval (fuel : nat) (G : gtab) (t : il) (env : list tvalue) (args : list tvalue) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
    match t with
    | Irel i => match inth i env with Some v => ok_apply n G v args | None => True end
    | Iatom g => match gget G g with Some v => ok_apply n G v args | None => if f_delta F g then True else ok_apply n G (Taccu (TAid g) nil) args end
    | Iprod na A B =>
        ok_eval n G A env nil /\
        (let vA := eval F mr gr hk n G A env nil in
         if is_bot vA then True else ok_apply n G (Tprod na vA (Tclos (Ilam na A B) env)) args)
    | Ilam _ _ _ => ok_apply n G (Tclos t env) args
    | Ilet na d A b =>
        if f_zeta F then
          ok_eval n G d env nil /\
          (let vd := eval F mr gr hk n G d env nil in
           if is_bot vd then True else ok_eval n G b (vd :: env) args)
        else ok_apply n G (Taccu (TAlet na d A b env) nil) args
    | Iapp f a =>
        match ctor_head f with
        | Some r =>
            let sh := mr_shape mr r in
            let np := fst sh in
            let ar := snd sh in
            if spine_len_is t np ar then
              ok_evfields n G t ar env nil /\
              match evfields F mr gr hk n G t ar env nil with
              | Some fs => ok_apply n G (Tblock r np t (tblock_env t ar env) fs) args
              | None => True
              end
            else
              ok_evargs n G (snd (spine t)) env /\
              match evargs F mr gr hk n G (snd (spine t)) env with
              | Some vs => ok_eval n G (Ictor r) env (vs ++ args)
              | None => True
              end
        | None =>
            ok_eval n G a env nil /\
            (let va := eval F mr gr hk n G a env nil in
             if is_bot va then True else ok_eval n G f env (va :: args))
        end
    | Ictor r =>
        if (let sh := mr_shape mr r in Nat.eqb (fst sh + snd sh) 0) then ok_apply n G (Tblock r 0 t nil nil) args
        else ok_apply n G (Taccu (TActor r) nil) args
    | Icase ci pars pr c brs =>
        ok_eval n G c env nil /\
        (let sc := force_val (eval F mr gr hk n G c env nil) in
         if is_bot sc then True else
         match iota_br F mr ci brs sc with
         | Some (ctx, b) =>
             let npar := ci_npar_i ci in
             match sc with
             | Tblock _ np bt prho fs =>
                 if Nat.leb np npar then True else ok_mkthunks n G (skipn npar (tblock_pars np bt)) prho
             | _ => True
             end /\
             (let fields :=
                match sc with
                | Tblock _ np bt prho fs =>
                    if Nat.leb np npar then skipn (npar - np) fs
                    else mkthunks F mr gr hk n G (skipn npar (tblock_pars np bt)) prho ++ fs
                | Taccu _ cargs => skipn npar cargs
                | _ => nil
                end in
              if has_let ctx then
                ok_mkthunks n G pars env /\
                ok_bind_ctx n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx (List.rev fields) /\
                ok_eval n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx (List.rev fields) ++ env) args
              else ok_eval n G b (List.rev_append fields env) args)
         | None =>
             match sing_fires F gr ci brs with
             | Some (nidx, b) =>
                 match nidx with
                 | O => ok_eval n G b env args
                 | S _ =>
                     hok_guard hok n G ci pars pr sc brs env /\
                     match hk_guard hk n G ci pars pr sc brs env with
                     | Some true => ok_eval n G b env args
                     | Some false => ok_apply n G (Taccu (TAswitch ci pars pr sc brs env) nil) args
                     | None => True
                     end
                 end
             | None => ok_apply n G (Taccu (TAswitch ci pars pr sc brs env) nil) args
             end
         end)
    | Iproj p c =>
        ok_eval n G c env nil /\
        (let sc := force_val (eval F mr gr hk n G c env nil) in
         if is_bot sc then True else
         if proj_fires F mr p sc then
           let i := pr_npars (ILLazyMachine.trd mr) p + pr_arg (ILLazyMachine.trd mr) p in
           match sc with
           | Tblock _ np bt prho fs =>
               if Nat.ltb i np then
                 match nth_error (tblock_pars np bt) i with
                 | Some q => ok_mkthunk n G q prho /\ ok_apply n G (mkthunk F mr gr hk n G q prho) args
                 | None => ok_apply n G (Taccu (TAproj p sc) nil) args
                 end
               else
                 match nth_error fs (i - np) with
                 | Some a => ok_apply n G a args
                 | None => ok_apply n G (Taccu (TAproj p sc) nil) args
                 end
           | Taccu _ cargs =>
               match nth_error cargs i with
               | Some a => ok_apply n G a args
               | None => ok_apply n G (Taccu (TAproj p sc) nil) args
               end
           | _ => ok_apply n G (Taccu (TAproj p sc) nil) args
           end
         else ok_apply n G (Taccu (TAproj p sc) nil) args)
    | Ifix mfix i => ok_apply n G (Tfix mfix env i) args
    | Ithunk p => ok_mkthunk n G p env /\ ok_apply n G (mkthunk F mr gr hk n G p env) args
    | Iforce p => ok_eval n G p env nil /\ ok_apply n G (force_val (eval F mr gr hk n G p env nil)) args
    end
  end

with ok_evargs (fuel : nat) (G : gtab) (l : list il) (env : list tvalue) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
      match l with
      | nil => True
      | a :: l' =>
          ok_eval n G a env nil /\
          (if is_bot (eval F mr gr hk n G a env nil) then True else ok_evargs n G l' env)
      end
  end

with ok_evfields (fuel : nat) (G : gtab) (t : il) (k : nat) (env : list tvalue) (acc : list tvalue) {struct fuel}
  : Prop :=
  match fuel with
  | O => False
  | S n =>
      match k with
      | O => True
      | S k' =>
          match t with
          | Iapp f a =>
              ok_eval n G a env nil /\
              (let v := eval F mr gr hk n G a env nil in
               if is_bot v then True else ok_evfields n G f k' env (v :: acc))
          | _ => True
          end
      end
  end

with ok_mkthunk (fuel : nat) (G : gtab) (p : il) (e : list tvalue) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n => ok_eval n G p e nil
  end

with ok_mkthunks (fuel : nat) (G : gtab) (ps : list il) (e : list tvalue) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n => match ps with nil => True | p :: ps' => ok_mkthunk n G p e /\ ok_mkthunks n G ps' e end
  end

with ok_bind_ctx (fuel : nat) (G : gtab) (mask : list bool) (parv : list tvalue) (cx : list (aname * option il))
    (rf : list tvalue) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
      match cx with
      | nil => True
      | (_, Some bd) :: cx' =>
          ok_bind_ctx n G (tl mask) parv cx' rf /\
          (if hd false mask then ok_mkthunk n G bd (bind_ctx F mr gr hk n G (tl mask) parv cx' rf ++ List.rev parv) else True)
      | (_, None) :: cx' => match rf with a :: rf' => ok_bind_ctx n G (tl mask) parv cx' rf' | nil => True end
      end
  end

with ok_apply (fuel : nat) (G : gtab) (v : tvalue) (args : list tvalue) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
  match args with
  | nil => True
  | _ :: _ =>
    match v with
    | Tthunk _ th => ok_apply n G (Thunk.force th) args
    | Tclos t rho => ok_grab n G v t rho args false
    | Tfix mfix rho i => ok_enter_fix n G v mfix rho i args false
    | Tpap f pargs skip =>
        match f with
        | Tclos t rho => if skip then ok_eval n G (tnest_body t) rho (pargs ++ args) else ok_grab n G f t rho (pargs ++ args) false
        | Tfix mfix rho i => ok_enter_fix n G f mfix rho i (pargs ++ args) skip
        | _ => True
        end
    | Tblock r np bt prho fs => ok_mkthunks n G (tblock_pars np bt) prho
    | Taccu a old =>
        match quot_pos gr a with
        | Some p =>
            match nth_error (old ++ args) p, nth_error (old ++ args) 3 with
            | Some node, Some fn =>
                hok_whnf hok n G node /\
                match hk_whnf hk n G node with
                | Some w =>
                    match quot_mk_arg gr w with
                    | Some m3 => ok_apply n G fn (m3 :: skipn (S p) (old ++ args))
                    | None => True
                    end
                | None => True
                end
            | _, _ => True
            end
        | None => True
        end
    | _ => True
    end
  end
  end

with ok_grab (fuel : nat) (G : gtab) (fn : tvalue) (t : il) (rho : list tvalue) (all : list tvalue) (skip : bool)
    {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
      match t with
      | Ilam _ _ _ => if f_beta F then ok_bind_nest n G fn t rho all all skip else True
      | _ => ok_eval n G t rho all
      end
  end

with ok_bind_nest (fuel : nat) (G : gtab) (fn : tvalue) (t : il) (env : list tvalue) (rest : list tvalue)
    (all : list tvalue) (skip : bool) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
      match t with
      | Ilam _ _ b =>
          match rest with
          | a :: rest' => ok_bind_nest n G fn b (a :: env) rest' all skip
          | nil => True
          end
      | _ => ok_eval n G t env rest
      end
  end

with ok_enter_fix (fuel : nat) (G : gtab) (fn : tvalue) (mfix : list (aname * il * nat * il)) (rho : list tvalue)
    (i : nat) (all : list tvalue) (skip : bool) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
  match nth_error mfix i with
  | None => True
  | Some d =>
      if skip then ok_grab n G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true
      else
        let r := fd_rarg d in
        if f_fix F && fd_rel_ok d && Nat.ltb r (length all) then
          match nth_error all r with
          | Some (Tthunk _ th) =>
              let w := Thunk.force th in
              if is_bot w then True else ok_grabrec n G fn d (tfix_env_from mfix rho (length mfix)) (treplace r w all)
          | Some _ => ok_grabrec n G fn d (tfix_env_from mfix rho (length mfix)) all
          | None => True
          end
        else ok_grabrec n G fn d (tfix_env_from mfix rho (length mfix)) all
  end
  end

with ok_grabrec (fuel : nat) (G : gtab) (fn : tvalue) (d : aname * il * nat * il) (rho : list tvalue)
    (all : list tvalue) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S n =>
  let r := fd_rarg d in
  let t := fd_body d in
  if f_fix F && fd_rel_ok d && Nat.ltb r (length all) &&
     match nth_error all r with Some a => tis_ctor a | None => false end then
    if f_beta F || Nat.eqb (tnest_arity t) 0 then ok_grab n G fn t rho all true
    else True
  else True
  end.

End KOk.

(** Unfold only at a successor fuel. *)
Arguments ok_eval F mr gr hk hok !fuel G t env args.
Arguments ok_evargs F mr gr hk hok !fuel G l env.
Arguments ok_evfields F mr gr hk hok !fuel G t k env acc.
Arguments ok_mkthunk F mr gr hk hok !fuel G p e.
Arguments ok_mkthunks F mr gr hk hok !fuel G ps e.
Arguments ok_bind_ctx F mr gr hk hok !fuel G mask parv cx rf.
Arguments ok_apply F mr gr hk hok !fuel G v args.
Arguments ok_grab F mr gr hk hok !fuel G fn t rho all skip.
Arguments ok_bind_nest F mr gr hk hok !fuel G fn t env rest all skip.
Arguments ok_enter_fix F mr gr hk hok !fuel G fn mfix rho i all skip.
Arguments ok_grabrec F mr gr hk hok !fuel G fn d rho all.

(** ** One-step unfoldings, in the shapes of [ILLazyTermBase]'s [u*_S] *)

Section Unfold.
Variables (F : flags) (mr : mreadings) (gr : grules) (hk : hooks) (hok : hooks_ok) (n : nat) (G : gtab).

Lemma uokapply_nil : forall v, ok_apply F mr gr hk hok (S n) G v [] = True.
Proof. reflexivity. Qed.

Lemma uokapply_S : forall v a args, ok_apply F mr gr hk hok (S n) G v (a :: args) =
  match v with
  | Tthunk _ th => ok_apply F mr gr hk hok n G (Thunk.force th) (a :: args)
  | Tclos t rho => ok_grab F mr gr hk hok n G v t rho (a :: args) false
  | Tfix mfix rho i => ok_enter_fix F mr gr hk hok n G v mfix rho i (a :: args) false
  | Tpap f pargs skip =>
      match f with
      | Tclos t rho => if skip then ok_eval F mr gr hk hok n G (tnest_body t) rho (pargs ++ a :: args)
                       else ok_grab F mr gr hk hok n G f t rho (pargs ++ a :: args) false
      | Tfix mfix rho i => ok_enter_fix F mr gr hk hok n G f mfix rho i (pargs ++ a :: args) skip
      | _ => True
      end
  | Tblock r np bt prho fs => ok_mkthunks F mr gr hk hok n G (tblock_pars np bt) prho
  | Taccu a0 old =>
      match quot_pos gr a0 with
      | Some p =>
          match nth_error (old ++ a :: args) p, nth_error (old ++ a :: args) 3 with
          | Some node, Some fn =>
              hok_whnf hok n G node /\
              match hk_whnf hk n G node with
              | Some w =>
                  match quot_mk_arg gr w with
                  | Some m3 => ok_apply F mr gr hk hok n G fn (m3 :: skipn (S p) (old ++ a :: args))
                  | None => True
                  end
              | None => True
              end
          | _, _ => True
          end
      | None => True
      end
  | _ => True
  end.
Proof. reflexivity. Qed.

Lemma uokgrab_S : forall fn t rho all skip, ok_grab F mr gr hk hok (S n) G fn t rho all skip =
  match t with
  | Ilam _ _ _ => if f_beta F then ok_bind_nest F mr gr hk hok n G fn t rho all all skip else True
  | _ => ok_eval F mr gr hk hok n G t rho all
  end.
Proof. reflexivity. Qed.

Lemma uokbind_nest_S : forall fn t env rest all skip, ok_bind_nest F mr gr hk hok (S n) G fn t env rest all skip =
  match t with
  | Ilam _ _ b =>
      match rest with
      | a :: rest' => ok_bind_nest F mr gr hk hok n G fn b (a :: env) rest' all skip
      | nil => True
      end
  | _ => ok_eval F mr gr hk hok n G t env rest
  end.
Proof. reflexivity. Qed.

Lemma uokenter_fix_S : forall fn mfix rho i all skip, ok_enter_fix F mr gr hk hok (S n) G fn mfix rho i all skip =
  match nth_error mfix i with
  | None => True
  | Some d =>
      if skip then ok_grab F mr gr hk hok n G fn (fd_body d) (tfix_env_from mfix rho (length mfix)) all true
      else
        if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) then
          match nth_error all (fd_rarg d) with
          | Some (Tthunk _ th) =>
              if is_bot (Thunk.force th) then True
              else ok_grabrec F mr gr hk hok n G fn d (tfix_env_from mfix rho (length mfix)) (treplace (fd_rarg d) (Thunk.force th) all)
          | Some _ => ok_grabrec F mr gr hk hok n G fn d (tfix_env_from mfix rho (length mfix)) all
          | None => True
          end
        else ok_grabrec F mr gr hk hok n G fn d (tfix_env_from mfix rho (length mfix)) all
  end.
Proof. reflexivity. Qed.

Lemma uokgrabrec_S : forall fn d rho all, ok_grabrec F mr gr hk hok (S n) G fn d rho all =
  if f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length all) &&
     match nth_error all (fd_rarg d) with Some a => tis_ctor a | None => false end then
    if f_beta F || Nat.eqb (tnest_arity (fd_body d)) 0 then ok_grab F mr gr hk hok n G fn (fd_body d) rho all true
    else True
  else True.
Proof. reflexivity. Qed.

Lemma uokeval_case_S : forall ci pars pr c brs env args,
  ok_eval F mr gr hk hok (S n) G (Icase ci pars pr c brs) env args =
  (ok_eval F mr gr hk hok n G c env [] /\
  (if is_bot (force_val (eval F mr gr hk n G c env [])) then True else
  match iota_br F mr ci brs (force_val (eval F mr gr hk n G c env [])) with
  | Some (ctx, b) =>
      match force_val (eval F mr gr hk n G c env []) with
      | Tblock _ np bt prho fs =>
          if Nat.leb np (ci_npar_i ci) then True else ok_mkthunks F mr gr hk hok n G (skipn (ci_npar_i ci) (tblock_pars np bt)) prho
      | _ => True
      end /\
      (if has_let ctx then
        ok_mkthunks F mr gr hk hok n G pars env /\
        ok_bind_ctx F mr gr hk hok n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx
          (List.rev (case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env [])))) /\
        ok_eval F mr gr hk hok n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx
                           (List.rev (case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env [])))) ++ env) args
      else ok_eval F mr gr hk hok n G b (List.rev_append (case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env []))) env) args)
  | None =>
      match sing_fires F gr ci brs with
      | Some (nidx, b) =>
          match nidx with
          | O => ok_eval F mr gr hk hok n G b env args
          | S _ =>
              hok_guard hok n G ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env /\
              match hk_guard hk n G ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env with
              | Some true => ok_eval F mr gr hk hok n G b env args
              | Some false => ok_apply F mr gr hk hok n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
              | None => True
              end
          end
      | None => ok_apply F mr gr hk hok n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args
      end
  end)).
Proof. reflexivity. Qed.

Lemma uokeval_proj_S : forall p c env args,
  ok_eval F mr gr hk hok (S n) G (Iproj p c) env args =
  (ok_eval F mr gr hk hok n G c env [] /\
  (if is_bot (force_val (eval F mr gr hk n G c env [])) then True else
  if proj_fires F mr p (force_val (eval F mr gr hk n G c env [])) then
    match force_val (eval F mr gr hk n G c env []) with
    | Tblock _ np bt prho fs =>
        if Nat.ltb (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) np then
          match nth_error (tblock_pars np bt) (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
          | Some q => ok_mkthunk F mr gr hk hok n G q prho /\ ok_apply F mr gr hk hok n G (mkthunk F mr gr hk n G q prho) args
          | None => ok_apply F mr gr hk hok n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
        else
          match nth_error fs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p - np) with
          | Some a => ok_apply F mr gr hk hok n G a args
          | None => ok_apply F mr gr hk hok n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
          end
    | Taccu _ cargs =>
        match nth_error cargs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
        | Some a => ok_apply F mr gr hk hok n G a args
        | None => ok_apply F mr gr hk hok n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
        end
    | _ => ok_apply F mr gr hk hok n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args
    end
  else ok_apply F mr gr hk hok n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) nil) args)).
Proof. reflexivity. Qed.

Lemma uokeval_app_S : forall f a env args,
  ok_eval F mr gr hk hok (S n) G (Iapp f a) env args =
  match ctor_head f with
  | Some r =>
      if Nat.eqb (spine_len (Iapp f a)) (mr_npars mr r + mr_arity mr r) then
        ok_evfields F mr gr hk hok n G (Iapp f a) (mr_arity mr r) env nil /\
        match evfields F mr gr hk n G (Iapp f a) (mr_arity mr r) env nil with
        | Some fs => ok_apply F mr gr hk hok n G (Tblock r (mr_npars mr r) (Iapp f a)
                                       (tblock_env (Iapp f a) (mr_arity mr r) env) fs) args
        | None => True
        end
      else
        ok_evargs F mr gr hk hok n G (snd (spine (Iapp f a))) env /\
        match evargs F mr gr hk n G (snd (spine (Iapp f a))) env with
        | Some vs => ok_eval F mr gr hk hok n G (Ictor r) env (vs ++ args)
        | None => True
        end
  | None =>
      ok_eval F mr gr hk hok n G a env nil /\
      (if is_bot (eval F mr gr hk n G a env nil) then True else ok_eval F mr gr hk hok n G f env (eval F mr gr hk n G a env nil :: args))
  end.
Proof.
  intros f a env args. cbn [ok_eval]. destruct (ctor_head f) as [r|]; [|reflexivity].
  rewrite spine_len_is_spec. reflexivity.
Qed.

Lemma uokeval_ctor_S : forall r env args, ok_eval F mr gr hk hok (S n) G (Ictor r) env args =
  if Nat.eqb (mr_npars mr r + mr_arity mr r) 0 then ok_apply F mr gr hk hok n G (Tblock r 0 (Ictor r) nil nil) args
  else ok_apply F mr gr hk hok n G (Taccu (TActor r) nil) args.
Proof. reflexivity. Qed.

Lemma uokeval_rel_S : forall i env args, ok_eval F mr gr hk hok (S n) G (Irel i) env args =
  match inth i env with Some v => ok_apply F mr gr hk hok n G v args | None => True end.
Proof. reflexivity. Qed.

Lemma uokeval_atom_S : forall g env args, ok_eval F mr gr hk hok (S n) G (Iatom g) env args =
  match gget G g with Some v => ok_apply F mr gr hk hok n G v args | None => if f_delta F g then True else ok_apply F mr gr hk hok n G (Taccu (TAid g) nil) args end.
Proof. reflexivity. Qed.

Lemma uokeval_prod_S : forall na A B env args, ok_eval F mr gr hk hok (S n) G (Iprod na A B) env args =
  (ok_eval F mr gr hk hok n G A env nil /\
  (if is_bot (eval F mr gr hk n G A env nil) then True
   else ok_apply F mr gr hk hok n G (Tprod na (eval F mr gr hk n G A env nil) (Tclos (Ilam na A B) env)) args)).
Proof. reflexivity. Qed.

Lemma uokeval_lam_S : forall na A b env args, ok_eval F mr gr hk hok (S n) G (Ilam na A b) env args =
  ok_apply F mr gr hk hok n G (Tclos (Ilam na A b) env) args.
Proof. reflexivity. Qed.

Lemma uokeval_let_S : forall na d A b env args, ok_eval F mr gr hk hok (S n) G (Ilet na d A b) env args =
  if f_zeta F then
    ok_eval F mr gr hk hok n G d env nil /\
    (if is_bot (eval F mr gr hk n G d env nil) then True else ok_eval F mr gr hk hok n G b (eval F mr gr hk n G d env nil :: env) args)
  else ok_apply F mr gr hk hok n G (Taccu (TAlet na d A b env) nil) args.
Proof. reflexivity. Qed.

Lemma uokeval_fix_S : forall mfix i env args, ok_eval F mr gr hk hok (S n) G (Ifix mfix i) env args =
  ok_apply F mr gr hk hok n G (Tfix mfix env i) args.
Proof. reflexivity. Qed.

Lemma uokeval_thunk_S : forall p env args, ok_eval F mr gr hk hok (S n) G (Ithunk p) env args =
  (ok_mkthunk F mr gr hk hok n G p env /\ ok_apply F mr gr hk hok n G (mkthunk F mr gr hk n G p env) args).
Proof. reflexivity. Qed.

Lemma uokeval_force_S : forall p env args, ok_eval F mr gr hk hok (S n) G (Iforce p) env args =
  (ok_eval F mr gr hk hok n G p env nil /\ ok_apply F mr gr hk hok n G (force_val (eval F mr gr hk n G p env nil)) args).
Proof. reflexivity. Qed.

Lemma uokmkthunk_S : forall p e, ok_mkthunk F mr gr hk hok (S n) G p e = ok_eval F mr gr hk hok n G p e [].
Proof. reflexivity. Qed.

Lemma uokmkthunks_S_nil : forall e, ok_mkthunks F mr gr hk hok (S n) G [] e = True.
Proof. reflexivity. Qed.

Lemma uokmkthunks_S_cons : forall p ps e, ok_mkthunks F mr gr hk hok (S n) G (p :: ps) e =
  (ok_mkthunk F mr gr hk hok n G p e /\ ok_mkthunks F mr gr hk hok n G ps e).
Proof. reflexivity. Qed.

Lemma uokbind_ctx_S_nil : forall mask parv rf, ok_bind_ctx F mr gr hk hok (S n) G mask parv [] rf = True.
Proof. reflexivity. Qed.

Lemma uokbind_ctx_S_let : forall mask parv na bd cx rf, ok_bind_ctx F mr gr hk hok (S n) G mask parv ((na, Some bd) :: cx) rf =
  (ok_bind_ctx F mr gr hk hok n G (tl mask) parv cx rf /\
   (if hd false mask then ok_mkthunk F mr gr hk hok n G bd (bind_ctx F mr gr hk n G (tl mask) parv cx rf ++ List.rev parv) else True)).
Proof. reflexivity. Qed.

Lemma uokbind_ctx_S_ass : forall mask parv na cx a rf, ok_bind_ctx F mr gr hk hok (S n) G mask parv ((na, None) :: cx) (a :: rf) =
  ok_bind_ctx F mr gr hk hok n G (tl mask) parv cx rf.
Proof. reflexivity. Qed.

Lemma uokbind_ctx_S_ass_nil : forall mask parv na cx, ok_bind_ctx F mr gr hk hok (S n) G mask parv ((na, None) :: cx) [] = True.
Proof. reflexivity. Qed.

Lemma uokevfields_0 : forall t env acc, ok_evfields F mr gr hk hok (S n) G t 0 env acc = True.
Proof. reflexivity. Qed.

Lemma uokevfields_S : forall t k env acc, ok_evfields F mr gr hk hok (S n) G t (S k) env acc =
  match t with
  | Iapp f a => ok_eval F mr gr hk hok n G a env [] /\
      (if is_bot (eval F mr gr hk n G a env []) then True else ok_evfields F mr gr hk hok n G f k env (eval F mr gr hk n G a env [] :: acc))
  | _ => True
  end.
Proof. intros [] k env acc; reflexivity. Qed.

Lemma uokevargs_nil : forall env, ok_evargs F mr gr hk hok (S n) G [] env = True.
Proof. reflexivity. Qed.

Lemma uokevargs_S : forall a l env, ok_evargs F mr gr hk hok (S n) G (a :: l) env =
  (ok_eval F mr gr hk hok n G a env [] /\ (if is_bot (eval F mr gr hk n G a env []) then True else ok_evargs F mr gr hk hok n G l env)).
Proof. reflexivity. Qed.

End Unfold.

(** ** Without readings (packet M)

    The trivial hooks' adequacy, and: at [gr_none] neither T1 nor T2 fires,
    so the adequacy of a run is the same at any two hooks and any two
    adequacies of them ([ILLazyMachine.eval_none_hk] for the values the
    clauses compute). *)

Definition hok_none : hooks_ok :=
  {| hok_guard := fun _ _ _ _ _ _ _ _ => True; hok_whnf := fun _ _ _ => True |}.

Section OkNone.
Variables (F : flags) (mr : mreadings) (hk hk' : hooks) (hok hok' : hooks_ok).

Local Abbreviation ON := (fun n =>
  (forall G t env args, ok_eval F mr gr_none hk hok n G t env args = ok_eval F mr gr_none hk' hok' n G t env args) /\
  (forall G l env, ok_evargs F mr gr_none hk hok n G l env = ok_evargs F mr gr_none hk' hok' n G l env) /\
  (forall G t k env acc, ok_evfields F mr gr_none hk hok n G t k env acc = ok_evfields F mr gr_none hk' hok' n G t k env acc) /\
  (forall G p e, ok_mkthunk F mr gr_none hk hok n G p e = ok_mkthunk F mr gr_none hk' hok' n G p e) /\
  (forall G ps e, ok_mkthunks F mr gr_none hk hok n G ps e = ok_mkthunks F mr gr_none hk' hok' n G ps e) /\
  (forall G mask parv cx rf,
     ok_bind_ctx F mr gr_none hk hok n G mask parv cx rf = ok_bind_ctx F mr gr_none hk' hok' n G mask parv cx rf) /\
  (forall G v args, ok_apply F mr gr_none hk hok n G v args = ok_apply F mr gr_none hk' hok' n G v args) /\
  (forall G fn t rho all skip,
     ok_grab F mr gr_none hk hok n G fn t rho all skip = ok_grab F mr gr_none hk' hok' n G fn t rho all skip) /\
  (forall G fn t env rest all skip,
     ok_bind_nest F mr gr_none hk hok n G fn t env rest all skip = ok_bind_nest F mr gr_none hk' hok' n G fn t env rest all skip) /\
  (forall G fn mfix rho i all skip,
     ok_enter_fix F mr gr_none hk hok n G fn mfix rho i all skip = ok_enter_fix F mr gr_none hk' hok' n G fn mfix rho i all skip) /\
  (forall G fn d rho all, ok_grabrec F mr gr_none hk hok n G fn d rho all = ok_grabrec F mr gr_none hk' hok' n G fn d rho all)).

Lemma ok_none_hk_all n : ON n.
Proof.
  induction n as [|n IH]; [repeat split; intros; reflexivity|].
  destruct IH as (Hev & Hargs & Hfl & Hth & Hths & Hbc & Hap & Hgr & Hbn & Hef & Hgrr).
  destruct (none_hk_all F mr hk hk' n) as (Kev & Kargs & Kfl & Kth & Kths & Kbc & Kap & Kgr & Kbn & Kef & Kgrr).
  repeat split; intros;
    repeat first
      [ progress rewrite ?Hev, ?Hargs, ?Hfl, ?Hth, ?Hths, ?Hbc, ?Hap, ?Hgr, ?Hbn, ?Hef, ?Hgrr,
                         ?Kev, ?Kargs, ?Kfl, ?Kth, ?Kths, ?Kbc, ?Kap, ?Kgr, ?Kbn, ?Kef, ?Kgrr,
                         ?sing_fires_none, ?quot_pos_none
      | progress simpl
      | match goal with |- context [match ?x with _ => _ end] => destruct x end ];
    reflexivity.
Qed.

Lemma ok_eval_none_hk n G t env args :
  ok_eval F mr gr_none hk hok n G t env args = ok_eval F mr gr_none hk' hok' n G t env args.
Proof. apply (ok_none_hk_all n). Qed.
Lemma ok_apply_none_hk n G v args :
  ok_apply F mr gr_none hk hok n G v args = ok_apply F mr gr_none hk' hok' n G v args.
Proof. apply (ok_none_hk_all n). Qed.

End OkNone.
