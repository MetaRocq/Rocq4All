#!/bin/bash
# Instrumented copy of the bench harness (UNARY=1: from extracted-unary,
# else extracted) into _build/lp/harness-{u,i} with stage timers (lp_h.ml) on
# the load: closure steps and their parts (atom_body, atom_leaves, lookups),
# mk_lazy_prog_of's parts (tables, trans of the bodies, trans of the goal,
# checks, mreadings, lindex), and the whole Cload run.  Measurement only.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); bench=$(cd "$here/.." && pwd); top=$(cd "$bench/../.." && pwd)
if [ "${UNARY:-0}" = 1 ]; then SRC=$bench/extracted-unary; B=$top/_build/lp/harness-u; else SRC=$bench/extracted; B=$top/_build/lp/harness-i; fi
rm -rf "$B"; mkdir -p "$B"
cp $SRC/*.ml $SRC/*.mli $bench/harness.ml "$here/lp_h.ml" "$here/lp_scale.ml" "$B/"
cd "$B"
python3 - <<'PY'
import re
def sub(f, old, new, count=1):
    s=open(f).read()
    if old not in s and ' O ' in old:  # the int build prints O as 0
        old=old.replace(' O ',' 0 '); new=new.replace(' O ',' 0 ')
    assert old in s, (f, old)
    s=s.replace(old,new,count); open(f,'w').write(s)
# harness mode padload ROW SIDE NPAD HEAD N: N loads + runs on the padded environment
sub('harness.ml','  | _ -> prerr_endline "usage:','''  | [_; "padload"; row; side; npad; head; n] ->
      let p = try List.assoc row rows with Not_found -> failwith ("unknown row " ^ row) in
      let env = p.BenchProblems.pb_env in
      let p = { p with BenchProblems.pb_env = Lp_scale.pad (int_of_string npad) (head = "head") env } in
      let eager = (side = "veager") in
      let ls = ref [] and rs = ref [] in
      for _ = 1 to int_of_string n do
        Gc.full_major ();
        let t0 = now () in
        let l = pval (BenchAll.vt_load eager p) in
        let t1 = now () in
        (match l with Some l -> ignore (pval (BenchAll.vt_run p l)) | None -> ());
        let t2 = now () in
        ls := (t1 -. t0) :: !ls; rs := (t2 -. t1) :: !rs
      done;
      Printf.printf "PAD\t%s\t%s\t%d\t%s\t%d\t%.4f\t%.4f\n" row side (Stdlib.List.length env) head (int_of_string npad)
        (median !ls *. 1e3) (median !rs *. 1e3)
  | _ -> prerr_endline "usage:''')
# profload: the fuel-free engines' own pre-test (vt_pre), as run's vt_timed
sub('harness.ml','        match BenchAll.value_pre p fuel with','        match (if side = "vlazy" || side = "veager" then BenchAll.vt_pre p else BenchAll.value_pre p fuel) with')
# whole load (BenchAll.vt_load)
sub('BenchAll.ml','let vt_load eager p =','let vt_load eager p = let r = vt_load0 eager p in { r with Partial.value = fun x -> Lp_h.t "load(total)" (fun () -> r.Partial.value x) }\nand vt_load0 eager p =')
s=open('BenchAll.ml').read(); s=s.replace('let vt_load eager p = let r','let rec vt_load eager p = let r',1); open('BenchAll.ml','w').write(s)
# closure steps (the direct-style loop)
sub('ValueDriverDirect.ml','(** val closure_d :','let closure_step a b c s = Lp_h.t "closure" (fun () -> LazyFront.closure_step a b c s)\n\n(** val closure_d :')
# parts of a closure step, lookups
sub('LazyFront.ml','(** val closure_step :','let atom_body a b c = Lp_h.t "closure.atom_body" (fun () -> atom_body a b c)\nlet atom_leaves a b c d = Lp_h.t "closure.atom_leaves" (fun () -> atom_leaves a b c d)\nlet atom_kids a b c = Lp_h.t "closure.atom_kids" (fun () -> atom_kids a b c)\nlet st_fold a b = Lp_h.t "closure.st_fold" (fun () -> st_fold a b)\nlet aset_mem k e c s = Lp_h.t "closure.aset_mem" (fun () -> aset_mem k e c s)\nlet aset_add k c s = Lp_h.t "closure.aset_add" (fun () -> aset_add k c s)\n\n(** val closure_step :')
sub('LazyFront.ml','let lz_inductive =\n  Obj.magic tred_inductive','let lz_inductive =\n  Obj.magic tred_inductive\nlet lz_lookup s k = Lp_h.t "lookup(tred_lookup)" (fun () -> Obj.magic tred_lookup s k)\nlet lz_inductive s i = Lp_h.t "lookup(tred_lookup)" (fun () -> Obj.magic tred_inductive s i)')
# mk_lazy_prog_of
f='VGTree.ml'
sub(f,'let mk_lazy_prog_of c _UU03a3_ _ _UU03c0_ t =\n  let lvl = front_level (Obj.magic _UU03a3_) in',
      'let rec mk_lazy_prog_of c s g p t = Lp_h.t "mk_prog" (fun () -> mk_lazy_prog_of0 c s g p t)\nand mk_lazy_prog_of0 c _UU03a3_ _ _UU03c0_ t =\n  let lvl = Lp_h.t "mk_prog.front_level" (fun () -> front_level (Obj.magic _UU03a3_)) in')
sub(f,'  let tb = lazy_tables ls in\n  let rd = lazy_readings ls tb in','  let tb = Lp_h.t "mk_prog.tables" (fun () -> lazy_tables ls) in\n  let rd = Lp_h.t "mk_prog.readings" (fun () -> lazy_readings ls tb) in')
sub(f,'  let gcl =\n    map','  let gcl = Lp_h.t "mk_prog.trans_bodies" @@ fun () ->\n    map')
sub(f,'  let code = trans_at (Obj.magic _UU03a3_) tb lvl _UU03c0_ O (Obj.magic t) in','  let code = Lp_h.t "mk_prog.trans_goal" (fun () -> trans_at (Obj.magic _UU03a3_) tb lvl _UU03c0_ O (Obj.magic t)) in\n  let mr = Lp_h.t "mk_prog.mreadings" (fun () -> lazy_mreadings (Obj.magic _UU03a3_) ls rd) in\n  let ok = Lp_h.t "mk_prog.checks" (fun () -> lazy_checks st.st_bad (cs_done c) (gidx_of_nat ng) code gcl) in\n  let ix = Lp_h.t "mk_prog.lindex" (fun () -> lindex_of ls) in')
sub(f,'(lazy_mreadings (Obj.magic _UU03a3_) ls rd)','mr')
sub(f,'(lazy_checks st.st_bad (cs_done c) ngi code gcl)','ok')
sub(f,'lp_ix = (lindex_of ls)','lp_ix = ix')
# the closure's start (front_level in load_body / closure_t)
sub(f,'let load_body delta decls _UU0393_ ts =\n  let t = goal_of ts in','let load_body delta decls _UU0393_ ts =\n  let t = goal_of ts in\n  Lp_h.cnt "load_body";')
# E sizing: per-slot translation timing, forced-slot marks
sub('VGTree.ml','  let gcl = Lp_h.t "mk_prog.trans_bodies" @@ fun () ->\n    map (fun x ->\n      option_map','  let gcl = Lp_h.t "mk_prog.trans_bodies" @@ fun () -> Lp_h.reset_slots ();\n    map (fun x -> Lp_h.slot_time @@ fun () ->\n      option_map')
sub('VGTree.ml','''         ((fun f -> lazy (f ())) (fun _ ->
           force_val (Lazy.force (Obj.magic th))))))))
  else Rocq_o_ret (Taccu ((TAid g0), []))''','''         ((fun f -> lazy (f ())) (fun _ -> Lp_h.mark g0;
           force_val (Lazy.force (Obj.magic th))))))))
  else Rocq_o_ret (Taccu ((TAid g0), []))''')
sub('harness.ml','  | _ -> prerr_endline "usage:','''  | [_; "eslot"; row; side; n] ->
      let p = try List.assoc row rows with Not_found -> failwith ("unknown row " ^ row) in
      let eager = (side = "veager") in
      let res = ref [] in
      for _ = 1 to int_of_string n do
        Gc.full_major ();
        let t0 = now () in
        let l = pval (BenchAll.vt_load eager p) in
        let t1 = now () in
        (match l with Some l -> ignore (pval (BenchAll.vt_run p l)) | None -> ());
        let t2 = now () in
        let ns = !Lp_h.nslots in
        let all = ref 0. and fc = ref 0. and fr = ref 0 and nf = ref 0 and allr = ref 0 in
        for i = 0 to ns - 1 do
          all := !all +. (!Lp_h.slot_cost).(i); allr := !allr + (!Lp_h.slot_refs).(i);
          if Hashtbl.mem Lp_h.forced (i + 1) then (incr nf; fc := !fc +. (!Lp_h.slot_cost).(i); fr := !fr + (!Lp_h.slot_refs).(i))
        done;
        res := (t1 -. t0, t2 -. t1, ns, !nf, !all, !fc, !allr, !fr) :: !res
      done;
      let med f = median (Stdlib.List.map f !res) in
      let (_, _, ns, nf, _, _, allr, fr) = Stdlib.List.hd !res in
      Printf.printf "ESLOT\t%s\t%s\t%.4f\t%.4f\t%d\t%d\t%.4f\t%.4f\t%d\t%d\n" row side
        (med (fun (a,_,_,_,_,_,_,_) -> a) *. 1e3) (med (fun (_,b,_,_,_,_,_,_) -> b) *. 1e3) ns nf
        (med (fun (_,_,_,_,a,_,_,_) -> a) *. 1e3) (med (fun (_,_,_,_,_,c,_,_) -> c) *. 1e3) allr fr
  | _ -> prerr_endline "usage:''')
PY
ulimit -s unlimited
if [ "${UNARY:-0}" = 1 ]; then
  { echo 'let default = let rec f = Datatypes.S f in f'
    echo 'let rec nat k = if k = 0 then Datatypes.O else Datatypes.S (nat (k - 1))'; } > fuel.ml
else
  { echo 'let default = max_int'; echo 'let nat (k : int) = k'; } > fuel.ml
fi
echo 'let of_float (x : float) = x' > float64.ml
echo 'let of_int (x : int) = x' > uint63.ml
FILES=$(ocamlfind ocamldep -sort *.ml *.mli)
FLAGS="-w -a"; if ocamlfind ocamlopt -config | grep -q '^flambda: true'; then FLAGS="$FLAGS -O3"; fi
for f in $FILES; do ocamlfind ocamlopt $FLAGS -package unix -c $f; done
CMX=$(for f in $FILES; do case $f in *.ml) echo ${f%.ml}.cmx;; esac; done)
ocamlfind ocamlopt $FLAGS -package unix -linkpkg $CMX -o harness
echo built $B/harness
