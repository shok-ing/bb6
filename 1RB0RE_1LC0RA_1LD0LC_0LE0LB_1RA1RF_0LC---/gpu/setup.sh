#!/usr/bin/env bash
# Build the engines and the base words (Linux, CUDA 12.8+, an RTX 5090 or another GPU with 32 GB).
#   bash gpu/setup.sh          W16, W20, W24 and the W24 tables: enough to check the whole log
#   BB6_TOP=25 bash gpu/setup.sh   also W25 (70.6 GB, about 80 GB of RAM) for the multi-GPU setup
# Each base word is checked against base_hashes.sha256. Safe to rerun: done steps are skipped.
set -euo pipefail
cd "$(dirname "$0")"
ARCH=${ARCH:-sm_120}                       # sm_120: RTX 50xx; e.g. sm_90 for H100
python3 -c "import numpy, numba" 2>/dev/null || { echo "needs python3 with numpy and numba"; exit 1; }
for e in engine5 engine6 engine7; do
  [ -x $e ] && [ $e -nt $e.cu ] || { echo "building $e"; nvcc -O3 -std=c++17 -arch=$ARCH -lineinfo $e.cu -o $e; }
done
check() {
  local want got
  want=$(grep "  $1\$" base_hashes.sha256 | cut -d' ' -f1)
  got=$(sha256sum "$1" | cut -d' ' -f1)
  [ "$want" = "$got" ] && echo "$1: hash OK" || { echo "$1: HASH MISMATCH ($got, want $want)"; exit 1; }
}
[ -f W16.bin ] || python3 make_w16.py
check W16.bin
[ -f W20.walk ] || ./engine5 --base-codes W16.bin --B 16 --G 4 --periods 256 \
                     --capture W20.walk --capture-half 2324522934 2>&1 | grep capture
check W20.walk
[ -f W24.walk ] || echo "W24.walk (about 20 minutes)"
[ -f W24.walk ] || ./engine5 --base-walk W20.walk --walk-half 2324522934 --B 20 --G 4 --periods 256 \
                     --capture W24.walk --capture-half 188286357654 2>&1 | grep capture
check W24.walk
A24="--base-walk W24.walk --walk-half 188286357654 --B 24 --GT 524288 --table t24g19"
[ -f t24g19.L5 ] || ./engine5 $A24 --G 48 --kc 6 --bootstrap-only 2>&1 | tail -1
for k in 0 1 2 3 4 5; do check t24g19.L$k; done
if [ "${BB6_TOP:-24}" -ge 25 ]; then
  [ -f W25.walk ] || echo "W25.walk (about an hour, CPU-bound)"
  [ -f W25.walk ] || ./engine7 --base-walk W24.walk --walk-half 188286357654 --B 24 --G 1 --F 1 --S 1 --periods 4 \
                       --capture W25.walk --capture-half 564859072962 2>&1 | grep capture
  check W25.walk
  NG=$(nvidia-smi -L | wc -l)
  [ -f t25g19.L7 ] || ./engine7 --base-walk W25.walk --walk-half 564859072962 --B 25 --G 47 --GT 524288 \
                        --table t25g19 --kc 8 --fast-tiles 262144 --gpus "$NG" --slice --bootstrap-only 2>&1 | tail -1
  for k in 0 1 2 3 4 5 6 7; do check t25g19.L$k; done
fi
echo "setup done"
