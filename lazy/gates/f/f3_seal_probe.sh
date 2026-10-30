#!/bin/sh
# F3: compile the seal probe (every assert_fails must hold).  Run from anywhere.
cd "$(dirname "$0")/../.." || exit 3
FL="-R ../vendor/partial/theories Partial -R ../utils/theories MetaRocq.Utils -R ../common/theories MetaRocq.Common -R ../pcuic/theories MetaRocq.PCUIC -R ../template-rocq/theories MetaRocq.Template -R ../template-pcuic/theories MetaRocq.TemplatePCUIC -R ../export/theories MetaRocq.Export -R ../safechecker/theories MetaRocq.SafeChecker -R theories MetaRocq.Lazy -R il2 IL2 -R legacy MetaRocq.LazyLegacy"
o=$(mktemp -d)
rocq compile $FL -w -all -o "$o/f3_seal_probe.vo" gates/f/f3_seal_probe.v && echo "ok: rows sealed"; rc=$?; rm -rf "$o" gates/f/f3_seal_probe.glob; exit $rc
