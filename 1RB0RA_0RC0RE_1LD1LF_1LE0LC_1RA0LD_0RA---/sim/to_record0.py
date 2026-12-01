"""From the start of a sweep (run/start349.json, sim/start.py) to record 0 of the related machine
1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- (384 periods of 4^24 later), both machines through the proved
checker on one GPU output. The related machine must arrive exactly at its record 0, steps included;
this machine's configuration there is compared with run/record0.json. About 15 minutes on one GPU.

    python3 sim/to_record0.py
"""
import json, os, tempfile, time
from lib import *

a = json.load(open(os.path.join(RUN, 'start349.json')))
r0 = ProofLog(RECORDS, readonly=True).record(0)
start = dict(odd=0, k=2, low=[3, 0] + [2] * 70, up=[2] * (a['C'] - 72))
rel, this = dict(start, L=a['L_ours'].rstrip('0')), dict(start, L=a['L_partner'].rstrip('0'))
work = tempfile.mkdtemp(prefix='r0_', dir=WORK)
counts = [32] * 12
paths = [os.path.join(work, 'r%02d.txt' % i) for i in range(12)]
t0 = time.time()
gpu_records(paths, 24, [2] * 48, counts, 0, 'r0%d_' % os.getpid(), first=True)
acc_o = acc_t = 0
for p in paths:
    eo, et = run_checker(rel, p, work), run_checker(this, p, work)
    acc_o += eo.pop('acc'); acc_t += et.pop('acc')
    rel, this = eo, et
    os.remove(p)
want = record_state(r0)
same = (rel['odd'], rel['k'], rel['low'], cells(rel)) == (want['odd'], want['k'], want['low'], cells(want))
print('1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- at its record 0: %s, steps %s' % ('SAME' if same else 'DIFFERENT',
      'SAME' if 773919 + acc_o == r0['steps'] else 'DIFFERENT'))
mine = dict(this, steps=a['steps_partner'] + acc_t)
json.dump(mine, open(os.path.join(WORK, 'record0.json'), 'w'))
ref = json.load(open(os.path.join(RUN, 'record0.json')))
print('this machine there: %s (steps from its blank tape %d); %.0f s' % (
    'SAME as run/record0.json' if mine == ref else 'DIFFERENT from run/record0.json', mine['steps'], time.time() - t0))
