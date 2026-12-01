"""The configuration at the end of the pass (work/pass_state.json, or run/pass_end.json) as a checkpoint for
the production driver (sim/real_run.py of the related machine 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---),
so this machine's own run can go on from there: W(25), the GPU pairs after that stretch, and a fresh
contact hybrid anchored there with this machine's step count.

    python3 sim/make_ck.py [run/pass_end.json]          writes work/start_ck.pkl
Then, on 4 GPUs with W(25) built (BB6_TOP=25 bash gpu/setup.sh in the related machine's folder):
    BB6_TOP=25 BB6_ENGINE=$REL/gpu/engine7 BB6_ENGINE_ARGS="--gpus 4 --slice --kc 8 --slack 0.15 --fast-tiles 269348" \\
      START_CK=work/start_ck.pkl RUN_DIR=work/run python3 $REL/sim/real_run.py
with REL=../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---.
"""
import json, os, pickle, sys
from lib import *
from stream_hybrid import StreamHybrid, load_protocol, bits_low

src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(WORK, 'pass_state.json')
S = json.load(open(src))
F = S.get('final', S)
e, n = F['end'], F['n_after']
w = 3 + n
assert F['B'] == 25 and (e['odd'], e['k']) == (w % 2, w // 2)
gpu24 = F['gpu24_after']
assert gpu24[0] == 2
gpu = gpu24[1:]
assert e['low'] == [3] + [2] * 24 + gpu
proto, base = load_protocol()
tape = np.zeros(1 << 14, dtype=np.uint8)
tape[12:12 + len(e['L'])] = np.frombuffer(e['L'].encode(), dtype=np.uint8) - 48
h = StreamHybrid(72, 72 + len(e['up']), list(e['up']), tape, proto, base, cmax=140)
h.n0, h.clock0, h.bits_ref = n, S['steps'], bits_low(25, gpu)
assert h.clock(n, 0, bits_low(25, gpu)) == S['steps']
pickle.dump(dict(B=25, gpu=gpu, n=n, V_low=0, hyb=h.snapshot(), period=F['period_after']),
            open(os.path.join(WORK, 'start_ck.pkl'), 'wb'))
print('checkpoint at 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---\'s bounce %d (this machine\'s %d), %d steps' % (348 + n, 349 + n, S['steps']))
