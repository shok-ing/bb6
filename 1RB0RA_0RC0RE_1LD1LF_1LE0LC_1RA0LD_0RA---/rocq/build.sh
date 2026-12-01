#!/usr/bin/env bash
# Check Partner.v together with the proofs of 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- (Rocq 9.x):   bash rocq/build.sh
# Compiles in a temporary folder and prints the assumptions of partner_halts_oracle.
set -euo pipefail
cd "$(dirname "$0")"
MAIN=../../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/rocq
if command -v rocq >/dev/null; then RC=(rocq compile); else RC=(coqc); fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp "$MAIN"/*.v Partner.v "$T"/
cd "$T"
for f in TM Reach Anchor Counter Wall Visits Sweep VisitSweep Hybrid Period PeriodLink Stream Fallback \
         RealMachine Count CountSweep ClockSweep HybridCount EngineCount RealCount Tables OracleRun OracleHalt Partner; do
  printf '%-12s ' "$f"; s=$(date +%s)
  "${RC[@]}" -Q . BB6 "$f.v"
  echo "$(( $(date +%s) - s ))s"
done
echo 'From BB6 Require Import Partner. Print Assumptions partner_halts_oracle.' > A.v
"${RC[@]}" -Q . BB6 A.v
