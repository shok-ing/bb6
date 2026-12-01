"""Recompute the run's first record (run/start.json) from the blank tape: the literal machine to
bounce 348 for the tape right of the cut, then 384 periods of W(24) on the GPU with the contact
hybrid, and compare the state byte for byte with run/start.json. About two minutes on one GPU
(gpu/setup.sh first).

    python3 sim/start.py
"""
import os, sys, time
import numpy as np
from hybrid import anchor_right_bits
from stream_hybrid import StreamHybrid, Runner, load_protocol, bits_low
from proof_log import encode, state_record

HERE = os.path.dirname(os.path.abspath(__file__))
S0, C, P = 72, 140, 384
proto, base = load_protocol()
tape = np.zeros(1 << 14, dtype=np.uint8)
rb = anchor_right_bits(C)                  # cells from pair C on at bounce 348, by the literal machine
tape[12:12 + len(rb)] = rb
hyb = StreamHybrid(S0, C, [2] * (C - S0), tape, proto, base, cmax=C)
t0 = time.time()
r, ck, h = Runner(S0, proto, base).run_level(dict(B=24, gpu=[2] * (S0 - 24), n=0, V_low=0, hyb=hyb.snapshot()), P)
assert r == 'DONE', r
steps = h.clock(ck['n'], ck['V_low'], bits_low(24, ck['gpu']))
print('%d periods of W(24) in %.0f s: bounce %d, %d steps' % (P, time.time() - t0, 348 + ck['n'], steps))
want = open(os.path.join(os.path.dirname(HERE), 'run', 'start.json'), 'rb').read().strip()
got = encode(state_record(0, ck, 24))
print('run/start.json:', 'SAME' if got == want else 'DIFFERENT')
sys.exit(0 if got == want else 1)
