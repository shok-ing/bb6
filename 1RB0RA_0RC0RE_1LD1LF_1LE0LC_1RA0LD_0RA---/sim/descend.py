"""If sim/pass.py stopped inside a stretch (this machine halts there): find the halting bounce as the runs
do. The checker stopped at the start of one W(24) record; split it into 256 records of 4^20 bounces, the
failing one into 256 of 4^16, and that one into records of 65,536 bounces made on the CPU from the pair
rule; the checker does the last one bounce by bounce, and the halting bounce. (Not needed for this
machine: it does not halt during the related machine's run; its halt was found by its own run.)

    python3 sim/descend.py
"""
import json, os, sys, tempfile
import numpy as np
from lib import *
from spot_check import low_bounces
from contact_fast import NS, OUT

S = json.load(open(os.path.join(WORK, 'pass_state.json')))
st = S['stop']
if st.get('halt') is not None:
    print('halts after %d steps from the blank tape' % (st['steps_at_k'] + st['halt'])); sys.exit(0)
k = st['k']
lines = open(os.path.join(WORK, 'queue', 'rec_%d.txt' % k)).read().splitlines()
plog = ProofLog(RECORDS, readonly=True)
ck = record_ckpt(json.loads(plog.raw(k).decode()))
gpu = [2] * (ck['B'] - 24) + list(ck['gpu'])
if st['record'] > 0:
    gpu = [int(c) for c in lines[st['record'] - 1].split()[2]][24:]
state, steps = st['state'], st['steps_at_k'] + st['state']['acc']
work = tempfile.mkdtemp(prefix='desc_', dir=WORK)
for B in (20, 16):
    gpu = [2] * 4 + gpu
    p = os.path.join(work, 'w%d.txt' % B)
    gpu_records([p], B, gpu, [256], 0, 'desc%d_' % os.getpid())
    r = run_checker(state, p, work)
    assert 'stop' in r, 'no stop at W(%d)' % B
    if r.get('halt') is not None:
        print('halts after %d steps from the blank tape' % (steps + r['halt'])); sys.exit(0)
    if r['record'] > 0:
        gpu = [int(c) for c in open(p).read().splitlines()[r['record'] - 1].split()[2]][B:]
    state, steps = r['state'], steps + r['state']['acc']
low = np.array([3] + [2] * 15 + gpu, dtype=np.int8)
odd = state['odd'] == 1
p = os.path.join(work, 'cpu.txt')
with open(p, 'w') as f:
    for i in range(4 ** 16 // 65536):
        w, vis = low_bounces(low, odd, 65536, NS, OUT)
        f.write('65536 %d %s %s\n' % (vis, ''.join(map(str, low.tolist())), ''.join(map(str, w.tolist())) or '-'))
r = run_checker(state, p, work)
assert r.get('halt') is not None, r
print('halts after %d steps from the blank tape (busy beaver count %d)' % (steps + r['halt'], steps + r['halt'] + 1))
