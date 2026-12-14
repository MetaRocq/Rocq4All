"""Install per-call DAG traversal tables in the native extraction."""
from pathlib import Path
import re


def memoize(folder, module, function, arguments, depth=False):
    path = folder / (module + ".ml")
    src = path.read_text()
    signature = f"let rec {function} {arguments} =\n  function"
    if src.count(signature) != 1:
        raise ValueError(f"{module}.{function} signature changed")
    start = src.index(signature)
    end = src.index("[@@@ocaml.text", start)
    # The other arguments are fixed during the traversal. Comparing terms by
    # identity is sufficient. Hash collisions must still check both key fields.
    if depth:
        key_type = "Ast.term * Datatypes.nat"
        equal = "(a,i) (b,j) = a == b && i = j"
        hash_key = "(term,_)"
        key = "term,k"
    else:
        key_type = "Ast.term"
        equal = "a b = a == b"
        hash_key = "term"
        key = "term"
    table = "Memo_" + function
    body = src[start+len(signature):end].rstrip()
    # Verify the invariant arguments at every call, including partial
    # applications under map. Reject changes to the extraction shape.
    pattern = (r"kn ninds (?:k|\(S k\)|\(add \((?:Datatypes\.)?length [^\n]+?\) k\)) u"
               if depth else arguments)
    calls = re.findall(r"\b" + function + " " + pattern + r"\b", " ".join(body.split()))
    if body.count(function) != len(calls):
        raise ValueError(f"review recursive calls to {function}")
    replacement = f"""module {table} = Stdlib.Hashtbl.Make (struct
  type t = {key_type}
  let equal {equal}
  let hash {hash_key} = Ast.cached_hash term
end)
let {function} {arguments} root =
  let memo = {table}.create 32 in
  let rec {function} {arguments} term =
    let key = {key} in
    match {table}.find_opt memo key with
    | Some answer -> answer
    | None ->
        let answer = match term with{body} in
        {table}.add memo key answer;
        answer
  in {function} {arguments} root
"""
    path.write_text(src[:start] + replacement + src[end:])


def install(folder):
    memoize(folder, "DefinitionHeights", "term_dependency_height", "lookup")
    memoize(folder, "PCUICToTemplateOccurrence", "template_no_ind_occ", "kn")
    memoize(folder, "PCUICToTemplate", "abstract_inductive_block", "kn ninds k u", True)
    memoize(folder, "TemplateIndCheck", "name_inductive_block", "kn ninds k u", True)



def replace_once(src, before, after):
    if src.count(before) != 1:
        raise ValueError(f"review native extraction site {before!r}")
    return src.replace(before, after)


def install_annotation(folder):
    path = folder / "LeanTranslate.ml"
    src = path.read_text()
    start = src.index("let rec amemo g k cs ctx t0 a =")
    end = src.index("[@@@ocaml.text", start)
    body = src[start:end]
    body = replace_once(body, "let rec amemo g k cs ctx t0 a =", '''let amemo globals skeleton stamp context term state =
  let cache = Fast_annotation.create () in
  let rec amemo g k cs ctx t0 a =
  if Fast_annotation.unchanged cache t0 then mret (t0, a) else''')
    body = replace_once(body, "       | None ->\n           mbind", '''       | None ->
           let key = Fast_annotation.key cache ctx t0 in
           match Fast_annotation.find cache key with
           | Some result -> am_ret cs s result a
           | None -> mbind''')
    body = replace_once(body, "let (t', a0) = pat in am_ret cs s t' a0))", '''let (t', a0) = pat in
                Fast_annotation.add cache key t';
                am_ret cs s t' a0))
  in amemo globals skeleton stamp context term state''')
    path.write_text(src[:start] + body + src[end:])

    path = folder / "template_first.ml"
    src = replace_once(path.read_text(),
                       "Driver.template_first_translate program state declaration",
                       "Fast_translation.translate program state declaration")
    path.write_text(src)


def install_translation(folder):
    # Reuse the generated recursive cases for all non-application nodes.
    # The new entry point owns its memo. Keep the public tmemo and its
    # persistent result available for callers that retain old states.
    here = Path(__file__).resolve().parent
    ast = folder / "Ast.ml"
    src = ast.read_text()
    start = src.index("let cached_intern_exact node =")
    end = src.index("let small_rels =", start)
    if "CachedExactTerms.find_opt" not in src[start:end]:
        raise ValueError("review extracted term interning")
    ast.write_text(src[:start] + (here / "fast_intern.ml.inc").read_text() + src[end:])

    path = folder / "LeanTranslate.ml"
    src = replace_once(path.read_text(), "let name_key_shared = Lean_name_key_cache.share",
                       "let name_key_shared = Fast_names.share")
    start = src.index("let rec tmemo st env m e k =")
    end = src.index("type amstate =", start)
    body = src[start:end]
    body = replace_once(body, "let rec tmemo", "  and tmemo")
    body = replace_once(body, "ParseTable.find s m", "SpineKeys.find_opt values s")
    body = replace_once(body, "Some p -> mret ((p, st), m)",
                        "Some p -> mret ((Lazy.force p, st), m)")
    start = body.index("                     mbind (tmemo st env m x kx)")
    end = body.index("                 | SkBind", start)
    if "store (app f0 [x0]) (tk_app_kids f0 kf0 kx0)" not in body[start:end]:
        raise ValueError("review extracted application translation")
    body = body[:start] + "                     collect st env m s x kx f kf []\n" + body[end:]
    entry = "let translate_annotated_sk st env e k ="
    src = replace_once(src, entry, (here / "fast_spine.ml.inc").read_text() + body +
                       "  in tmemo st env () e k\n" + entry)
    src = replace_once(src, "tmemo st env ParseTable.empty e k", "tmemo_spine st env e k")
    src = replace_once(src, "  let cache = Fast_annotation.create () in", """  let cache = Fast_annotation.create () in
  let module Answers = Fast_annotation.Annotations in
  let answers = Answers.create 16 in
  let am_find cs s _ = Answers.find_opt answers (cs,s) in
  let am_ret cs s t state =
    match am_find cs s state with
    | Some previous -> mret (previous,state)
    | None -> Answers.add answers (cs,s) t; mret (t,state)
  in""")
    path.write_text(src)

    path = folder / "template_first.ml"
    src = replace_once(path.read_text(), "let translate ?on_declaration",
                       "let translate_unscoped ?on_declaration")
    path.write_text(replace_once(src, "let import started path =", """let translate ?on_declaration started declarations groups skeletons =
  Fast_names.with_scope (fun () ->
    translate_unscoped ?on_declaration started declarations groups skeletons)
let import started path ="""))


if __name__ == "__main__":
    install(Path.cwd())
    install_annotation(Path.cwd())
    install_translation(Path.cwd())
