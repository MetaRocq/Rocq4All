#!/usr/bin/env python3
"""Bounded public-checker measurements; a timeout is an incomplete check.

Kept separate from test_import.py because the baseline checker does not finish
the sparse-case fixture promptly. Additional CSLib exports can be passed as
positional inputs. JSON output contains the exact executable and input hashes.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def text(value):
    return value.decode("utf-8", errors="replace") if isinstance(value, bytes) else value or ""


def measure(checker, source, limit):
    with tempfile.TemporaryDirectory(prefix="sparse-case-check-") as directory:
        command = [str(checker), str(source), str(Path(directory) / "checked.ndjson")]
        started = time.monotonic()
        try:
            result = subprocess.run(
                command, capture_output=True, timeout=limit,
                env={**os.environ, "OCAMLRUNPARAM": "b,l=512M"},
            )
            status = {0: "accepted", 1: "rejected", 2: "import_refused"}.get(
                result.returncode, "error"
            )
            code, stdout, stderr = result.returncode, result.stdout, result.stderr
        except subprocess.TimeoutExpired as error:
            status, code, stdout, stderr = "incomplete", None, error.stdout, error.stderr
        return {
            "input": str(source), "input_sha256": digest(source),
            "status": status, "returncode": code,
            "seconds": round(time.monotonic() - started, 6),
            "limit_seconds": limit, "stdout": text(stdout), "stderr": text(stderr),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("inputs", nargs="*", type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    checker = args.checker.resolve(strict=True)
    sources = args.inputs or [Path(__file__).with_name("SparseMatcherProbe.ndjson")]
    rows = [measure(checker, source.resolve(strict=True), args.timeout) for source in sources]
    print(json.dumps({"checker": str(checker), "checker_sha256": digest(checker),
                      "results": rows}, indent=2))
    # Do not report a successful regression run when no verdict was obtained.
    return 0 if all(row["status"] == "accepted" for row in rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
