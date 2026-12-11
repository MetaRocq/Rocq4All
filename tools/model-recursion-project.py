#!/usr/bin/env python3
"""Merge the canonical common/PCUIC/checker/model/recursion source graph.

The source files retain their component directories and logical namespaces.
Only the build graph is shared, so dependencies can cross components
without making their whole-project Make targets circular.
"""
from pathlib import Path
import posixpath
import shlex
import sys

ROOT = Path(__file__).resolve().parents[1]
COMPONENTS = ("common", "pcuic", "safechecker", "setmodel", "recursion")


def project_tokens(component, filename):
    source = ROOT / component / filename
    return shlex.split(source.read_text(), comments=True)


def root_path(component, path):
    return posixpath.normpath(posixpath.join(component, path))


def main():
    seen = set()
    lines = []
    for component in COMPONENTS:
        for filename in ("_RocqProject.in", "metarocq-config"):
            tokens = project_tokens(component, filename)
            i = 0
            while i < len(tokens):
                token = tokens[i]
                if token in ("-R", "-Q"):
                    entry = (token, root_path(component, tokens[i + 1]), tokens[i + 2])
                    i += 3
                elif token == "-I":
                    entry = (token, root_path(component, tokens[i + 1]))
                    i += 2
                elif token.endswith(".v"):
                    entry = (root_path(component, token),)
                    i += 1
                else:
                    raise SystemExit(f"Unsupported project token in {component}/{filename}: {token}")
                if entry not in seen:
                    seen.add(entry)
                    lines.append(" ".join(shlex.quote(x) for x in entry))
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
