#!/usr/bin/env python3
"""PROTOTYPE (lazy port, WP-B2): shrink the extracted row data.

Extraction prints every kername of a quoted term as a bytestring literal
((String.String (Rocq_x43, (String.String ...)))), so the quoted values
and environments of the rows are 85 MB of OCaml.  This rewrites
extracted/BenchRows.ml (in place): every closed bytestring literal is
hoisted into one top-level binding and referred to by name.  The program
is unchanged up to sharing (the literals are immutable constructor values).

Usage: share_literals.py extracted/BenchRows.ml
(idempotent: a file it already shared is left unchanged)
"""
import re
import sys

HEAD = "(String.String ("


def matching(s, i):
    """index just past the parenthesised expression starting at s[i] == '('"""
    depth = 0
    n = len(s)
    j = i
    while j < n:
        c = s[j]
        if c == '(':
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                return j + 1
        j += 1
    raise ValueError("unbalanced")


TOKEN_OK = re.compile(r"^[\s(),]*((String\.String|String\.EmptyString|Rocq_x[0-9a-f]{2}|x[0-9a-f]{2})[\s(),]*)*$")


def hoist(s, head, prefix, check):
    table = {}
    out = []
    i = 0
    n = len(s)
    while True:
        j = s.find(head, i)
        if j < 0:
            out.append(s[i:])
            break
        k = matching(s, j)
        lit = s[j:k]
        if check and not TOKEN_OK.match(lit):
            # not a closed literal (should not happen); copy the head and go on
            out.append(s[i:j + 1])
            i = j + 1
            continue
        key = re.sub(r"\s+", " ", lit)
        name = table.get(key)
        if name is None:
            name = f"{prefix}_{len(table)}"
            table[key] = name
        out.append(s[i:j])
        out.append(name)
        i = k
    body = "".join(out)
    defs = "".join(f"let {name} = {key}\n" for key, name in table.items())
    return body, defs, len(table)


# closed constructor values, innermost first: bytestrings, then the atoms
# of quoted terms (constants, inductives, constructors with their names)
HEADS = [(HEAD, "bs", True), ("(Rocq_tConstruct (", "kc", False),
         ("(Rocq_tInd (", "ki", False), ("(Rocq_tConst (", "kk", False)]


MARK = "(* shared by share_literals.py *)\n"


def main(path):
    s = open(path).read()
    n = len(s)
    # idempotent: a second pass (e.g. `make unary` re-running `coq`'s recipe)
    # would re-hoist the table's own literals into self-aliases `let bs_N = bs_N`
    if s.startswith(MARK) or re.search(r"^let bs_0 = ", s, re.M):
        print(f"{path}: already shared, unchanged")
        return
    alldefs = ""
    for head, prefix, check in HEADS:
        s, defs, count = hoist(s, head, prefix, check)
        # a later table may mention earlier names: keep the order
        alldefs += defs
        print(f"  {prefix}: {count} distinct values")
    m = re.search(r"^(let|type) ", s, re.M)
    pos = m.start() if m else 0
    out = MARK + s[:pos] + alldefs + s[pos:]
    open(path, "w").write(out)
    print(f"{path}: {n} -> {len(out)} bytes")


if __name__ == "__main__":
    main(sys.argv[1])
