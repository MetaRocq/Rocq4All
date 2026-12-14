"""Smoke-test guard dispatch and the two recursor translation modes."""
from pathlib import Path
import re
import subprocess
import sys


def main(checker, contracted):
    root = Path(__file__).resolve().parents[2] / "tools/lean-template-import/tests"
    for fixture in ("ClosedCertificates", "NestedMutual"):
        source = root / (fixture + ".ndjson")
        result = subprocess.run([checker, "--lean", "--template-first", source],
                                capture_output=True, text=True)
        counts = re.search(
            r"^structural-guard calls=(\d+) direct=(\d+) nested=(\d+) rejected=(\d+)$",
            result.stderr, re.MULTILINE)
        if result.returncode or result.stdout.strip() != "ACCEPT" or not counts:
            sys.exit(f"{fixture}: guard run failed\n{result.stdout}{result.stderr}")
        calls, direct, nested, rejected = map(int, counts.groups())
        if not calls or rejected or calls != direct + nested:
            sys.exit(f"{fixture}: inconsistent guard counts {counts.group()}")
        if contracted and not direct:
            sys.exit(f"{fixture}: no contracted rule passed the direct check")
        if fixture == "NestedMutual" and not nested:
            sys.exit("Expected the nested check to handle mutual recursion")
        print(f"{fixture}: {counts.group()}")

    # An unguarded entry point must not masquerade as a guarded run.
    other = subprocess.run([checker, "--lean", "--incremental", "--ln", source],
                           capture_output=True, text=True)
    if other.returncode != 2 or "structural guard requires --template-first" not in other.stderr:
        sys.exit(f"Unexpected incremental verdict\n{other.stdout}{other.stderr}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2] == "1")
