"""Write gpu/W16.bin, the base word of depth 16 (one byte per signal: 0 O0, 1 O1, 2 E): the signals
that leave stage 15 during one period of 4^16 bounces from the anchor (bounce 348, stage 0 in state 3,
stages 1..15 fresh), computed on the CPU from the stage rule (about a minute with numba).

    python3 gpu/make_w16.py
"""
import os, sys
import numpy as np
import numba as nb
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'sim'))
from contact_fast import NS, OUT


@nb.njit(cache=True)
def base_period(B, NS, OUT):
    """One period of 4^B bounces of stages 0..B-1 from [3, 2, ..., 2] at bounce 348 (bounce 349 is
    odd: input O0). Returns the codes leaving stage B-1, the entries into stages 0..B-1, and the
    stage states after the period."""
    st = np.full(B, 2, np.int8)
    st[0] = 3
    nb_ = 1 << (2 * B)
    out = np.empty(nb_, np.int8)
    m = 0
    ent = 0
    for n in range(1, nb_ + 1):
        c = 2 if (348 + n) % 2 == 0 else 0          # E on even bounces, O0 on odd
        j = 0
        while c != 3 and j < B:
            s = st[j]
            st[j] = NS[s, c]
            c = OUT[s, c]
            j += 1
        ent += j
        if c != 3:
            out[m] = c
            m += 1
    return out[:m], ent, st


w, ent, st = base_period(16, NS, OUT)
assert st[0] == 3 and (st[1:] == 2).all(), 'stages 0..15 did not return to the anchor'
assert len(w) == 3 ** 16, len(w)
w.astype(np.uint8).tofile(os.path.join(HERE, 'W16.bin'))
print('W16.bin: %d signals, %d entries into stages 0..15' % (len(w), ent))
