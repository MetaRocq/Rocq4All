"""Read the checker's logical load paths from its source manifest.

This also supports older, flat checkouts used as benchmark baselines.
"""

import argparse
import os
from pathlib import Path
import shlex


def checker_flags(root, prefix=None):
    project = Path(root) / "safechecker"
    manifest = project / "_RocqProject.in"
    tokens = shlex.split(manifest.read_text(), comments=True)
    flags = []
    for i, token in enumerate(tokens):
        if token in ("-R", "-Q") and i + 2 < len(tokens):
            directory, namespace = tokens[i + 1:i + 3]
            # A caller's prefix denotes safechecker/theories. Guard instances
            # are siblings of safechecker and retain their original namespaces.
            path = Path(directory)
            if path.parts[:2] == ("..", "guard"):
                base = Path(root) if prefix is None else Path(prefix).parent.parent
                physical = base / path.relative_to("..")
            elif namespace in ("MetaRocq.SafeChecker", "MetaRocq.UntypedSafeChecker"):
                base = project / "theories" if prefix is None else Path(prefix)
                physical = base / path.relative_to("theories")
            else:
                continue
            flags.extend([token, str(physical), namespace])
    if not flags:
        raise ValueError(f"no SafeChecker load paths in {manifest}")
    return flags


def project_flags(root, project, namespace):
    if project == "safechecker":
        return checker_flags(root)
    if namespace in ("Template", "TemplatePCUIC"):
        template = template_dir(root)
        if namespace == "TemplatePCUIC":
            physical = template / "translation" if template.name == "template" else Path(root) / "template-pcuic" / "theories"
        else:
            physical = template / "theories"
        return ["-R", str(physical), "MetaRocq." + namespace]
    flags = ["-R", str(Path(root) / project / "theories"), "MetaRocq." + namespace]
    partial = Path(root) / "utils" / "partial"
    if project == "utils" and partial.is_dir():
        flags.extend(["-R", str(partial), "Partial"])
    return flags


def template_dir(root):
    combined = Path(root) / "template"
    return combined if combined.is_dir() else Path(root) / "template-rocq"


def checker_source(root, module):
    matches = list((Path(root) / "safechecker" / "theories").rglob(module + ".v"))
    manifest = Path(root) / "safechecker" / "_RocqProject.in"
    if manifest.exists():
        matches.extend(Path(root) / name[3:] for name in shlex.split(manifest.read_text(), comments=True)
                       if name.startswith("../guard/") and Path(name).name == module + ".v"
                       and (Path(root) / name[3:]).is_file())
    if len(matches) != 1:
        raise ValueError(f"expected one {module}.v in {root}, found {len(matches)}")
    return matches[0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--prefix", help="physical path to safechecker/theories for the caller")
    parser.add_argument("--lines", action="store_true", help="one argument per line for shell arrays")
    parser.add_argument("--targets", nargs="+", metavar="MODULE",
                        help="print relative .vo targets for make -C safechecker")
    args = parser.parse_args()
    if args.targets:
        print("\n".join(os.path.relpath(checker_source(args.root, name).with_suffix(".vo"),
                                       args.root / "safechecker") for name in args.targets))
    else:
        flags = checker_flags(args.root, args.prefix)
        print("\n".join(flags) if args.lines else shlex.join(flags))
