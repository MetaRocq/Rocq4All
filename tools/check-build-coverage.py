#!/usr/bin/env python3
"""Check Rocq source registration and, optionally, successful build artifacts."""

import argparse
from collections import defaultdict
import hashlib
import os
from pathlib import Path
import re
import shlex
import sys


# These are deliberately outside the theory manifests. Keep the list exact:
# new files must be registered or given an explicit build route here.
LOCAL = {
    "pipeline/Driver.v": "pipeline",
    "pipeline/DelayedReduction.v": "pipeline",
    "pipeline/OraclePrefix.v": "pipeline",
    "pipeline/Inputs.v": "pipeline",
    "pipeline/RecentIntern.v": "pipeline",
    "pipeline/RecentInternExtract.v": "pipeline",
    "pipeline/LNReplayPolicy.v": "pipeline",
    "pipeline/LNHeadReplay.v": "pipeline",
    "pipeline/LNReplayInstances.v": "pipeline",
    "pipeline/LNReplayExtract.v": "pipeline",
    "pipeline/NatLitRef.v": "natlit-tests",
    "pipeline/NatLitExtract.v": "natlit-tests",
    "pipeline/DeclarationIndexExtract.v": "pipeline",
    "pipeline/SyntaxSharingExtract.v": "pipeline",
    "pipeline/NatLitNative.v": "natlit-tests",
    "safechecker/benchmarks/ConversionBenchmarks.v": "conversion-benchmarks",
}
EXTERNAL = {
    "pipeline/ReadbackExtract.v": "pipeline/Makefile readback_checker.exe (opt-in extraction)",
    "guard/Tests/Tree/ModelNestedListFixTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "tools/lean-arena-pipeline/extraction/Extract.v":
        "tools/lean-arena-pipeline/extraction/extract.sh (external extraction setup)",
    "tools/lean-arena-pipeline/plugin/theories/Loader.v":
        "tools/lean-arena-pipeline/build_all.sh (external rocq4all-arena.plugin)",
    "tools/lean-arena-pipeline/tests/SortPoly.v":
        "tools/lean-arena-pipeline/test-sort-specialization.py (external plugin tests)",
    "tools/lean-arena-pipeline/tests/SortPolySProp.v":
        "tools/lean-arena-pipeline/test-sort-specialization.py (external plugin tests)",
    "tools/lean-arena-pipeline/tests/SortPolyConstraints.v":
        "tools/lean-arena-pipeline/test-sort-specialization.py (external plugin tests)",
    "setmodel/tests/Legacy/GateImplicationCounterexample.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/GateGapWitnesses.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Core/ModelAccessTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Core/ModelContextInsertionTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Replay/Regressions/GuardNonrecursiveBranches.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Replay/Regressions/LeanGuardReconstruction.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Replay/Regressions/LeanGuardBoundary.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Replay/Regressions/ModelLeanGuardTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/AmbientMethodsTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/MultipleBlocksTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ScopedDescentBoundary.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ScopedFixBoundary.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ScopedStreamBoundary.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ScopedFieldsTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ReadbackSolvesTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/RoseReadback.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ReadbackConsistencyTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ReadbackEnvironmentTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/NestedReadbackTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/RegistryBoundary.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/AutomaticNestedTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/NestedMethodTyping.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Regressions/ModelNestedGuardTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Tests/ModelListCallback.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Tests/ModelRecursorFamily.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Rose/ModelClosedRecursor.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Rose/ModelRoseGuard.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Global/ModelGlobalGuard.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Tests/ModelMutualGuardTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Global/ModelGuardEnvironment.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Rose/ModelRosePlan.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Rose/ModelClosedRecursorTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Global/ModelGlobalGuardTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Tests/Walk/ModelWalkGuard.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "guard/Nested/Tests/RoseSizeGuardTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelBlockNTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelBlockGTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelFamTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelFamExtTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/LeanAccTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ReplayClosedNat.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelNestedShapeTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelContPolyTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelContNooccTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelContCumulTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelContOracleTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelContCompTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Inductive/ModelNestedShapeCTests.v": "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMutualSyntaxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMutualDeclarationsTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedCapturePruningTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedGenericMaterialCapturesTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedGenericHeadCapturesTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedProjectionMutual.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedRepeatedSpecializationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedBornChecksTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedBornTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedCandidateObservationsTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedCompilationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedCompositionalRealizationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedConstructorAbstractionTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedCvTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedEnvClientTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedEnvTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedJointPositivityTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedKKBornFoldTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedLetterTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedMutualBoxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedMutualListTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedObservationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedOpeningTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedPassTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedRealizationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedSourceTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedSubstitutedPrefixTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedTelescopeReconstructionTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedTelescopeTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedUniverseGuardTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedUpIndTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/ModelNestedUxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedCaptureTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedCompiledTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMutualBoxTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMvpCheckTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMvpCompileTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMvpElabTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMvpMutualizeKTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMvpMutualizeKVariantTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMvpMutualizeTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedMvpReannotTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedObservationTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedRepeatedCheckingTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/NestedSourceCaptureKernelTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests/Legacy/SupportedNestedTests.v":
        "setmodel/Makefile tests (opt-in, _RocqTests.in)",
    "setmodel/tests-long/ConvSpec.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecA.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecB.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecC1.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecC2.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecC3.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/ConvSpecDefs.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingTransparent.v":
        "setmodel/Makefile long-test-transparent (opt-in)",
    "setmodel/tests-long/TypingTransparentGuard.v":
        "setmodel/Makefile long-test-transparent (opt-in)",
    "setmodel/tests-long/TypingTransparentDirect.v":
        "setmodel/Makefile long-test-transparent (opt-in)",
    "setmodel/tests-long/TypingTransparentModel.v":
        "setmodel/Makefile long-test-transparent (opt-in)",
    "setmodel/tests-long/TypingEnvModel.v":
        "setmodel/Makefile long-test-envmodel (opt-in, about 2 min)",
    "setmodel/tests-long/TypingTopDefs.v":
        "setmodel/Makefile long-test-typing (opt-in)",
    "setmodel/tests-long/ConvSpecT.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptance.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceDefs.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceDefs3.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceOne.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP0.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP1.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP2.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptanceP3.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-long/TypingAcceptancePar.v":
        "setmodel/Makefile long-test, long-test-par, long-test-cs (opt-in, hours)",
    "setmodel/tests-extracted/CsList.v":
        "setmodel/tests-extracted/run.sh via make check-cs-extracted (opt-in)",
}
IGNORED_DIRS = {".git", "_build", "_opam", "extracted"}


def make_graph(root):
    """Read the top-level file's literal target/dependency and submake rules."""
    graph, projects = {}, {}
    target = None
    for line in (root / "Makefile").read_text().splitlines():
        rule = re.match(r"^([\w.-]+):\s*(.*)$", line)
        if rule:
            target = rule[1]
            graph.setdefault(target, set()).update(rule[2].split("#", 1)[0].split())
        elif line.startswith("\t") and target:
            child = re.search(r"\$\(MAKE\) -C ([\w/-]+)(?:\s|$)", line)
            if child:
                projects.setdefault(child[1], set()).add(target)
    return graph, projects


def reachable(graph, target):
    seen, pending = set(), [target]
    while pending:
        item = pending.pop()
        if item not in seen:
            seen.add(item)
            pending.extend(graph.get(item, ()))
    return seen


def inspect(root, built=False, local=False):
    sources = {p.relative_to(root).as_posix() for p in root.rglob("*.v")
               if not (set(p.relative_to(root).parts) & IGNORED_DIRS)}
    registrations = defaultdict(list)
    errors = []
    graph, projects = make_graph(root)
    core_targets = reachable(graph, "all")
    local_targets = reachable(graph, "all-local")
    for directory in sorted(p for p in root.iterdir() if p.is_dir()):
        manifests = list(directory.glob("_*RocqProject.in"))
        # Prefer source templates over the generated project files.
        manifests += [p for p in directory.glob("_*RocqProject")
                      if not p.with_name(p.name + ".in").exists()]
        for manifest in sorted(manifests):
            if not (projects.get(directory.name, set()) & core_targets):
                errors.append(f"project absent from make all: {manifest.relative_to(root)}")
            for token in shlex.split(manifest.read_text(), comments=True):
                if token.endswith(".v"):
                    # Shared guard sources are registered by the project that builds them.
                    source = Path(os.path.normpath(directory / token)).relative_to(root).as_posix()
                    registrations[source].append(manifest.relative_to(root).as_posix())
    for source, manifests in sorted(registrations.items()):
        if len(manifests) != 1:
            errors.append(f"duplicate registration: {source}: {', '.join(manifests)}")
    for source in sorted(sources - registrations.keys() - LOCAL.keys() - EXTERNAL.keys()):
        errors.append(f"unregistered source: {source}")
    for source in sorted((registrations.keys() | LOCAL.keys() | EXTERNAL.keys()) - sources):
        errors.append(f"missing source: {source}")
    for source, target in LOCAL.items():
        if target not in local_targets:
            errors.append(f"{source}: {target} absent from make all-local")
    if built:
        expected = registrations.keys() | (LOCAL.keys() if local else set())
        for name in sorted(expected & sources):
            source = root / name
            auxiliary = source.with_name("." + source.stem + ".aux")
            lines = auxiliary.read_text().splitlines() if auxiliary.exists() else []
            header = lines[0].split() if lines else []
            digest = hashlib.md5(source.read_bytes()).hexdigest()
            if (not source.with_suffix(".vo").is_file() or len(header) < 2
                    or header[1] != digest
                    or not any('vo_compile_time "' in line for line in lines)):
                errors.append(f"no successful build for current source: {name}")
    return sources, registrations, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", action="store_true",
                        help="also require .vo and successful source-matching .aux files")
    parser.add_argument("--local", action="store_true",
                        help="include pipeline and benchmark artifacts with --built")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    sources, registrations, errors = inspect(root, args.built, args.local)
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        return 1
    print(f"{len(sources)} Rocq sources accounted for: {len(registrations)} in make all, "
          f"{len(LOCAL)} additional in make all-local, {len(EXTERNAL)} external arena sources.")
    for source, route in EXTERNAL.items():
        print(f"  External: {source}: {route}")
    if args.built:
        count = len(registrations) + (len(LOCAL) if args.local else 0)
        print(f"All {count} selected sources have successful, source-matching build artifacts.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
