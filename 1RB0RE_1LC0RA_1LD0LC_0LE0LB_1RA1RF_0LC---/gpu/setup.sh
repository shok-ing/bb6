#!/usr/bin/env bash
# Build the engines and the base words (Linux, CUDA 12.8+, python3 with numpy and numba).
#   bash gpu/setup.sh            W16, W20, W24 and its tables: checks at W24 need a 32 GB card
#   bash gpu/setup.sh 23         W23 (7.8 GB) and its tables instead of W24: cards with 16 GB
#   bash gpu/setup.sh 22         W22 (2.6 GB) and its tables instead of W24: cards with 8 GB or more
#   BB6_TOP=25 bash gpu/setup.sh also W25 (70.6 GB, about 80 GB of RAM) for the multi-GPU setup
# Each base word and table is checked against base_hashes.sha256. Safe to rerun: done steps are skipped.
set -euo pipefail
cd "$(dirname "$0")"
B=${1:-24}
case $B in
  22) HALF=20920706406 ;;
  23) HALF=62762119218 ;;
  24) HALF=188286357654 ;;
  *) echo "base must be 22, 23 or 24"; exit 1 ;;
esac
ARCH=${ARCH:-sm_120}                       # sm_120: RTX 50xx; sm_89: RTX 40xx; sm_86: RTX 30xx; sm_90: H100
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
if [ ! -f W$B.walk ]; then
  echo "W$B.walk by capture from W20 (W24: about 20 minutes)"
  if [ $B = 24 ]; then
    ./engine5 --base-walk W20.walk --walk-half 2324522934 --B 20 --G 4 --periods 256 \
      --capture W24.walk --capture-half $HALF 2>&1 | grep capture
  else
    G=$((B - 20))
    ./engine5 --base-walk W20.walk --walk-half 2324522934 --B 20 --G $G --F $G --S 1 --periods $((4 ** G)) \
      --capture W$B.walk --capture-half $HALF 2>&1 | grep capture
  fi
fi
check W$B.walk
[ -f t${B}g19.L5 ] || ./engine5 --base-walk W$B.walk --walk-half $HALF --B $B --GT 524288 --table t${B}g19 \
                        --G $((72 - B)) --kc 6 --bootstrap-only 2>&1 | tail -1
for k in 0 1 2 3 4 5; do check t${B}g19.L$k; done
if [ $B = 24 ] && [ "${BB6_TOP:-24}" -ge 25 ]; then
  [ -f W25.walk ] || echo "W25.walk (about an hour, CPU-bound)"
  [ -f W25.walk ] || ./engine7 --base-walk W24.walk --walk-half 188286357654 --B 24 --G 1 --F 1 --S 1 --periods 4 \
                       --capture W25.walk --capture-half 564859072962 2>&1 | grep capture
  check W25.walk
  NG=$(nvidia-smi -L | wc -l)
  [ -f t25g19.L7 ] || ./engine7 --base-walk W25.walk --walk-half 564859072962 --B 25 --G 47 --GT 524288 \
                        --table t25g19 --kc 8 --fast-tiles 262144 --gpus "$NG" --slice --bootstrap-only 2>&1 | tail -1
  for k in 0 1 2 3 4 5 6 7; do check t25g19.L$k; done
fi
echo "setup done (base word W$B)"
