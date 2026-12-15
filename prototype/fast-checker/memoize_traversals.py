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


# Reuse each physical subterm's result for a single traversal. The environment
# and universe instance are fixed inside the generated local recursion.
def share_traversal(folder, module, name, params, term):
    path = folder / (module + ".ml")
    source = path.read_text()
    arguments = r"\s+".join([name, *params.split()])
    header = re.search(r"let rec " + arguments + r"\s+" + term + r"\s*=", source)
    if not header:
        raise SystemExit(f"Cannot find extracted {name}")
    end = source.index("[@@@ocaml.text", header.end())
    body, count = re.subn(r"\b" + arguments + r"\b", "visit", source[header.end():end])
    if not count or name in body:
        raise SystemExit(f"Unexpected recursion in {name}")
    prefix = "" if module == "Ast" else "Ast."
    replacement = f"""
let {name} {params} root =
  let module Memo = Hashtbl.Make (struct
    type t = {prefix}term
    let equal a b = a == b
    let hash = {prefix}cached_hash
  end) in
  let cache = Memo.create 32 in
  let rec visit node =
    match Memo.find_opt cache node with
    | Some result -> result
    | None ->
        let result = compute node in
        Memo.add cache node result;
        result
  and compute {term} ={body}
  in
  visit root
"""
    path.write_text(source[:header.start()] + replacement + source[end:])


def install(folder):
    share_traversal(folder, "TemplateDirectDeclarationCheck", "direct_cast_view_delta",
                    "declarations signature_backend valid_instance", "raw")
    share_traversal(folder, "TemplateContract", "term_forall", "p", "t")
    share_traversal(folder, "Ast", "subst_instance_constr", "u", "c")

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
    body = replace_once(body, "let rec amemo g k cs ctx t0 a =", '''let fast_amemo globals skeleton stamp context term state =
  let cache = Fast_annotation.create () in
  let rec amemo g k cs ctx t0 a =
  if Fast_annotation.unchanged cache t0 then mret (t0, a) else''')
    # The outer identity check subsumes the two original tree walks.
    if body.count("if annotation_fixed t0") != 2:
        raise ValueError("review annotation shortcut")
    body = re.sub(r"if annotation_fixed t0\s+then mret \(t0, a\)\s+else\s+", "", body)
    body = replace_once(body, "       | None ->\n           mbind", '''       | None ->
           let key = Fast_annotation.key cache ctx t0 in
           match Fast_annotation.find cache key with
           | Some result -> am_ret cs s result a
           | None -> mbind''')
    body = replace_once(body, "let (t', a0) = pat in am_ret cs s t' a0))", '''let (t', a0) = pat in
                Fast_annotation.add cache key t';
                am_ret cs s t' a0))
  in amemo globals skeleton stamp context term state''')
    src = replace_once(src, "amemo st0.st_globals kt", "fast_amemo st0.st_globals kt")
    path.write_text(src[:end] + body + src[end:])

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
    start = src.index("let cached_recent_nodes =")
    end = src.index("let cached_Rocq_tRel x =", start)
    if "CachedExactTerms.find_opt" not in src[start:end]:
        raise ValueError("review extracted term interning")
    ast.write_text(src[:start] + (here / "fast_intern.ml.inc").read_text() + src[end:])

    path = folder / "LeanTranslate.ml"
    src = replace_once(path.read_text(), "let name_key_shared = Lean_name_key_cache.share",
                       "let name_key_shared = Fast_names.share")
    for name, recursive in (("kn_shared", "false"), ("kn_rec_shared", "true")):
        start = src.index(f"let {name} n mask =")
        end = src.index("[@@@ocaml.text", start)
        if src[start:end].count("(name_key n)") != 1:
            raise ValueError(f"review name rendering in {name}")
        src = src[:end] + f"let {name} = Fast_names.kernel_key {recursive} {name}\n" + src[end:]
    start = src.index("let rec tmemo st env m e k =")
    end = src.index("type amstate =", start)
    body = src[start:end]
    body = replace_once(body, "let rec tmemo", "  and tmemo")
    body = replace_once(body, "StampMemo.find s m", "SpineKeys.find_opt values s")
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
    src = replace_once(src, "tmemo st env StampMemo.empty e k", "tmemo_spine st env e k")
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
    path.write_text(replace_once(src, "let import_lean started (declarations, groups, skeletons) =", """let translate ?on_declaration started declarations groups skeletons =
  Fast_names.with_scope (fun () ->
    translate_unscoped ?on_declaration started declarations groups skeletons)
let import_lean started (declarations, groups, skeletons) ="""))


def install_arity(folder):
    # Some Lean arities hide indices behind an abbreviation. Only unfold
    # a short telescope. Retain the subsequent length and sort checks.
    path = folder / "LeanTranslate.ml"
    src = path.read_text()
    start = src.index("let build_inductive st env uctx mask i =")
    end = src.index("[@@@ocaml.text", start)
    body = replace_once(src[start:end], "       let (ds, result) = products ty in",
                        """       let expected = Nat.add i.xi_nparams i.xi_nindices in
       let (visible, _) = products ty in
       let arity =
         if PeanoNat.Nat.ltb (length visible) expected
         then expose_inductive_arity st0.st_globals expected ty
         else mret ty in
       mbind arity (fun ty ->
       let (ds, result) = products ty in""")
    body = replace_once(body, "i.xi_ctors st3))))))", "i.xi_ctors st3)))))))")
    path.write_text(src[:start] + """let rec expose_inductive_arity g remaining term =
  let expose =
    match term with
    | Rocq_tProd _ | Rocq_tSort _ -> mret term
    | _ -> whnf g term in
  mbind expose (fun head ->
    match remaining, head with
    | S n, Rocq_tProd (_, _, name, domain, body) ->
      mbind (expose_inductive_arity g n body) (fun body' ->
        mret (Rocq4all_Cached_Term_Ast_0.cached_Rocq_tProd name domain body'))
    | _, _ -> mret head)

""" + body + src[end:])


if __name__ == "__main__":
    install(Path.cwd())
    install_annotation(Path.cwd())
    install_translation(Path.cwd())
    install_arity(Path.cwd())
