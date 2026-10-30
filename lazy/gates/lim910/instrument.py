#!/usr/bin/env python3
"""WP-urp-lim910: build an UNVERIFIED counting copy of the extracted pipeline.

    instrument.py SRC_EXTRACTED SHELL_DIR OUT_DIR

Copies SRC_EXTRACTED/*.ml{,i} and SHELL_DIR/{byte_string,shell,main,export_tests}.ml into OUT_DIR, adds decl.ml
(a counter printed at exit on stderr as one DECLCOUNT line) and patches, without changing any value:
  - ValueDirectEntries.ml: the three fallbacks conversion_or / types_or / head_or count, per request
    kind, the answers of the engine entry (KIND:engine) and the fallbacks to the split step
    (KIND:fallback); the staged view's decline (KIND:noview) (the quotient decline KIND:quot is gone,
    WP-Q Q4: checked absent);
  - ValueTreeEntries.ml: the head entry's shortcut (head:shape_input), the machine's answer with a
    head shape (head:machine_shape) or without (head:machine_none: neutral, stuck match, ...),
    the types entry's syntactic shortcut (types:syntactic);
  - ValueTreeEngine.ml: the comparison entry's syntactic and SProp shortcuts (conversion:syntactic,
    conversion:sprop).
  - TemplateConversionTwoContexts.ml (NF-0): EXECUTIONS of the split body's arms (split:compare_step,
    split:neutral_step, split:whnf_step/infer_step/sort_step) and the local step's requests of the
    old conversion (split:import_compare[:case_type], split:import_neutral), see below.
Every pattern must match (else exit 3).
"""
import os, re, shutil, sys

src, shell, out = sys.argv[1:4]
os.makedirs(out, exist_ok=True)
for f in os.listdir(src):
    if f.endswith('.ml') or f.endswith('.mli'):
        shutil.copy(os.path.join(src, f), out)
for f in ('byte_string.ml', 'shell.ml', 'main.ml', 'export_tests.ml'):
    p = os.path.join(shell, f)
    if os.path.exists(p):
        shutil.copy(p, out)

def patch(name, pairs):
    path = os.path.join(out, name)
    txt = open(path).read()
    for old, new, count in pairs:
        n = txt.count(old)
        if n != count:
            print('instrument.py: %s: expected %d occurrence(s) of %r, found %d' % (name, count, old, n), file=sys.stderr)
            sys.exit(3)
        txt = txt.replace(old, new)
    open(path, 'w').write(txt)

def counted(kind):
    return ('let %s_or engine fallback =\n'
            '  p_bind engine (fun answer -> match answer with\n'
            '    | Some a -> Decl.hit "%s:engine"; p_ret (Some a)\n'
            '    | None -> Decl.hit "%s:fallback"; fallback)\n' % (kind, kind, kind))

patch('ValueDirectEntries.ml', [
    ('let conversion_or =\n  engine_or\n', counted('conversion'), 1),
    ('let types_or =\n  engine_or\n', counted('types'), 1),
    ('let head_or =\n  engine_or\n', counted('head'), 1),
    # the quotient decline ([quot_declining_entries]) is gone since the quotient packets (WP-Q Q4,
    # pr8-quot-int): checked absent (count 0)
    ('else (fun _ _ _ _ _ -> p_ret None)', 'else (fun _ _ _ _ _ -> Decl.hit "conversion:quot"; p_ret None)', 0),
    ('else (fun _ _ _ -> p_ret None)', 'else (fun _ _ _ -> Decl.hit "types:quot"; p_ret None)', 0),
    ('else (fun _ _ -> p_ret None)', 'else (fun _ _ -> Decl.hit "head:quot"; p_ret None)', 0),
    ('    | Some d -> e.en_compare d u _UU0393_ a s t0 u0\n    | None -> p_ret None',
     '    | Some d -> e.en_compare d u _UU0393_ a s t0 u0\n    | None -> Decl.hit "conversion:noview"; p_ret None', 1),
    ('    | Some d -> e.en_types d u _UU0393_ a b\n    | None -> p_ret None',
     '    | Some d -> e.en_types d u _UU0393_ a b\n    | None -> Decl.hit "types:noview"; p_ret None', 1),
    ('    | Some d -> e.en_head d u _UU0393_ a\n    | None -> p_ret None',
     '    | Some d -> e.en_head d u _UU0393_ a\n    | None -> Decl.hit "head:noview"; p_ret None', 1),
])
patch('ValueTreeEntries.ml', [
    ('  if head_shape a\n  then p_ret (Some a)', '  if head_shape a\n  then (Decl.hit "head:shape_input"; p_ret (Some a))', 1),
    ('(fun o -> p_ret (head_answer p0 (length _UU0393_) o))',
     '(fun o -> let h = head_answer p0 (length _UU0393_) o in '
     '(match h with Some _ -> Decl.hit "head:machine_shape" | None -> Decl.hit "head:machine_none"); p_ret h)', 1),
])
# value_types_pw / value_compare_pw: the syntactic shortcut is the first `then p_ret (Some true)`
path = os.path.join(out, 'ValueTreeEntries.ml'); txt = open(path).read()
m = re.search(r'(let value_types_pw [^\n]*\n\s+if [^\n]*\n\s+then )p_ret \(Some true\)', txt)
if not m: print('instrument.py: value_types_pw shortcut not found', file=sys.stderr); sys.exit(3)
txt = txt[:m.end(1)] + '(Decl.hit "types:syntactic"; p_ret (Some true))' + txt[m.end():]
open(path, 'w').write(txt)
path = os.path.join(out, 'ValueTreeEngine.ml'); txt = open(path).read()
m = re.search(r'(let value_compare_pw [^\n]*\n\s+if [^\n]*\n\s+then )p_ret \(Some true\)\n(\s+else if [^\n]*\n\s+then )p_ret \(Some true\)', txt)
if not m: print('instrument.py: value_compare_pw shortcuts not found', file=sys.stderr); sys.exit(3)
txt = (txt[:m.start()] + m.group(1) + '(Decl.hit "conversion:syntactic"; p_ret (Some true))\n' + m.group(2)
       + '(Decl.hit "conversion:sprop"; p_ret (Some true))' + txt[m.end():])
open(path, 'w').write(txt)

# NF-0 (NOFALLBACK-PLAN §2.3 P0): count EXECUTIONS of the split body's arms
# (TemplateSplit.step: one call per request of the old split run, whoever asked: the `_or`
# fallbacks above or the inference prelude of engine_conversion_full), per arm:
#   split:compare_step   both compare arms (split_local request_compare, split_compare)
#   split:neutral_step   both neutral arms
#   split:whnf_step / split:infer_step / split:sort_step   the local arm by request kind
# and, at template_split_import (a LOCAL step, i.e. the old inference/whnf, asking the old
# conversion): split:import_compare / split:import_neutral, plus split:import_compare:case_type
# when the compared type is tCase-headed (after tProd/tLambda/tLetIn bodies, tApp/tCast heads).
patch('TemplateConversionTwoContexts.ml', [
    ('    (match q0 with\n     | Rocq_request_compare (_UU0393_, a, s, t0, u) ->\n       Obj.magic compare_step',
     '    (match q0 with\n     | Rocq_request_compare (_UU0393_, a, s, t0, u) ->\n       Decl.hit "split:compare_step"; Obj.magic compare_step', 1),
    ('     | Rocq_request_neutral (_UU0393_, t0, u) ->\n       Obj.magic neutral_step',
     '     | Rocq_request_neutral (_UU0393_, t0, u) ->\n       Decl.hit "split:neutral_step"; Obj.magic neutral_step', 1),
    ('     | x ->\n       template_split_import (TemplatePartial.step',
     '     | x ->\n       Decl.hit (match x with Rocq_request_whnf _ -> "split:whnf_step" | Rocq_request_infer _ -> "split:infer_step"\n'
     '         | Rocq_request_sort _ -> "split:sort_step" | _ -> "split:other_step");\n       template_split_import (TemplatePartial.step', 1),
    ('  | Rocq_split_compare (_UU0393_, a, s, _UU0394_, b, r, t0, u) ->\n    Obj.magic compare_step',
     '  | Rocq_split_compare (_UU0393_, a, s, _UU0394_, b, r, t0, u) ->\n    Decl.hit "split:compare_step"; Obj.magic compare_step', 1),
    ('  | Rocq_split_neutral (_UU0393_, _UU0394_, t0, u) ->\n    Obj.magic neutral_step',
     '  | Rocq_split_neutral (_UU0393_, _UU0394_, t0, u) ->\n    Decl.hit "split:neutral_step"; Obj.magic neutral_step', 1),
    ('   | Rocq_request_compare (_UU0393_, a, s, t0, u) ->\n     Rocq_o_rec ((Rocq_split_compare',
     '   | Rocq_request_compare (_UU0393_, a, s, t0, u) ->\n     Decl.hit "split:import_compare";\n'
     '     if Decl.case_type (Obj.magic a) then Decl.hit "split:import_compare:case_type";\n     Rocq_o_rec ((Rocq_split_compare', 1),
    ('   | Rocq_request_neutral (_UU0393_, t0, u) ->\n     Rocq_o_rec ((Rocq_split_neutral',
     '   | Rocq_request_neutral (_UU0393_, t0, u) ->\n     Decl.hit "split:import_neutral";\n     Rocq_o_rec ((Rocq_split_neutral', 1),
])

open(os.path.join(out, 'decl.ml'), 'w').write(r'''
(* urp-lim910: UNVERIFIED request counter (scratch instrumentation, not part of the build). *)
let tbl : (string, int) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 64
let hit s = Stdlib.Hashtbl.replace tbl s (1 + try Stdlib.Hashtbl.find tbl s with Not_found -> 0)
let () = Stdlib.at_exit (fun () ->
  let l = Stdlib.Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl [] in
  let l = Stdlib.List.sort compare l in
  Stdlib.Printf.eprintf "DECLCOUNT%s\n%!" (Stdlib.String.concat "" (Stdlib.List.map (fun (k, v) -> Stdlib.Printf.sprintf " %s=%d" k v) l)))
(* NF-0: a type whose head, under tProd/tLambda/tLetIn bodies and tApp/tCast heads, is a tCase *)
let rec case_type (t : Ast.term) = match t with
  | Ast.Rocq_tCase _ -> true
  | Ast.Rocq_tProd (_, _, b) | Ast.Rocq_tLambda (_, _, b) | Ast.Rocq_tLetIn (_, _, _, b) -> case_type b
  | Ast.Rocq_tApp (f, _) | Ast.Rocq_tCast (f, _, _) -> case_type f
  | _ -> false
''')
print('instrumented copy in', out)
