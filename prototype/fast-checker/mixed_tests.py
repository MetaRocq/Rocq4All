"""Regression tests for the two opt-in Template guard builds."""
from pathlib import Path
import re
import subprocess
import sys


def main(checker, mode):
    fixtures = Path(__file__).resolve().parents[2] / "tools/lean-template-import/tests"
    for name in ("ClosedCertificates", "NestedCases", "ListFold"):
        test = fixtures / (name + ".ndjson")
        result = subprocess.run([checker, "--lean", "--template-first", test],
                                capture_output=True, text=True, timeout=120)
        counts = re.search(rf"^mixed-guard mode={mode} calls=(\d+) direct=(\d+) "
                           r"case=(\d+) list=(\d+) rejected=0 pending=0 unsupported=0$",
                           result.stderr, re.MULTILINE)
        if counts is None or result.returncode or result.stdout.strip() != "ACCEPT":
            sys.exit(f"{name} unexpected mixed guard verdict\n{result.stdout}{result.stderr}")
        calls, structural, cases, lists = map(int, counts.groups())
        if (structural == 0 or calls != structural + cases + lists
                or (lists > 0) != (name == "ListFold")
                or (cases > 0) != (name == "NestedCases")):
            sys.exit(f"{name} unexpected dispatch counts {counts.group(0)}")
        print(name, result.stdout.strip(), counts.group(0))


if __name__ == "__main__":
    main(*sys.argv[1:])
