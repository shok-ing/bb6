#!/usr/bin/env bash
# Check the proofs and build the extracted checker (Rocq 9.x; OCaml with zarith for the checker).
#   bash rocq/build.sh
# Compiles in a temporary folder, so nothing is written next to the sources except checker/checker.
set -euo pipefail
cd "$(dirname "$0")"
SRC=$PWD
if command -v rocq >/dev/null; then RC=(rocq compile); else RC=(coqc); fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp ./*.v "$T"/
mkdir -p "$T/checker"
cp checker/driver.ml "$T/checker/"
cd "$T"
for f in TM Reach Anchor Counter Wall Visits Sweep VisitSweep Hybrid Period PeriodLink Stream Fallback \
         RealMachine Count CountSweep ClockSweep HybridCount EngineCount RealCount Tables OracleRun OracleHalt \
         Fold Family30 Family33 Extract; do
  printf '%-12s ' "$f"
  s=$(date +%s)
  "${RC[@]}" -Q . BB6 "$f.v"
  echo "$(( $(date +%s) - s ))s"
done
echo
"${RC[@]}" -Q . BB6 Assumptions.v
echo
if command -v ocamlfind >/dev/null; then
  (cd checker && ocamlfind ocamlopt -package zarith -linkpkg oracle.mli oracle.ml driver.ml -o checker 2>/dev/null)
  cp checker/checker "$SRC/checker/checker"
  echo "checker built: rocq/checker/checker"
else
  echo "ocamlfind not found: proofs checked, checker not built"
fi
