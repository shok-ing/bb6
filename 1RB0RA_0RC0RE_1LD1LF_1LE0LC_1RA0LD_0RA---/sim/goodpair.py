"""The tails of this machine and of 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---, visit by visit. At that
machine's bounce 348 this machine's tape is its tape with 1010 inserted in the tail. Before contact the
tail changes only when a signal gets through the counter to it (a visit), always the same way, so both
tails can be run on their own, visit after visit, by the literal machine: the cells from the cut (pair
140) on, entered in state E and left in state B. Prints where the inserted word is after each visit,
until the two tails are no longer one word apart.

    python3 sim/goodpair.py
"""
import os, sys
import numpy as np
import numba as nb
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), '1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---', 'sim'))
from literal import NEXT, WRITE, MOVE, run


@nb.njit(cache=True)
def excursion(tape, start_state, maxsteps):
    """The literal machine from cell 0 of `tape` in start_state until the head leaves it on the left.
    Returns (0 left / 1 halted / 2 overflow, steps, exit state)."""
    head, state, steps = 0, start_state, 0
    while True:
        sym = tape[head]
        nxt = NEXT[state, sym]
        if nxt == -1:
            return 1, steps, state
        tape[head] = WRITE[state, sym]
        head += MOVE[state, sym]
        state = nxt
        steps += 1
        if head < 0:
            return 0, steps, state
        if head >= tape.shape[0] or steps >= maxsteps:
            return 2, steps, state


def visit(tape):
    """One visit: in at the cut in state E, out in state B, then the 7-step wiggle (in E, out B)."""
    for _ in range(2):
        code, s, q = excursion(tape, 4, 10 ** 12)
        assert code == 0 and q == 1, (code, q)


def string(t):
    nz = np.nonzero(t)[0]
    return ''.join(map(str, t[:nz[-1] + 1]))


status, steps, bounces, head, tape, rs, rh, rr, off = run(348, 1 << 22, 1)
t0 = tape[-1032 + 6 * 140 + off:]
t0 = t0[:np.nonzero(t0)[0][-1] + 1]
rel = np.zeros(1 << 16, np.uint8); rel[:len(t0)] = t0
this = np.zeros(1 << 16, np.uint8); p = 325
this[:p] = t0[:p]; this[p:p + 4] = [1, 0, 1, 0]; this[p + 4:p + 4 + len(t0) - p] = t0[p:]
for v in range(1, 161):
    visit(rel); visit(this)
    a, b = string(rel), string(this)
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    ok = len(b) == len(a) + 4 and b[i + 4:] == a[i:]
    if not ok:
        print('visit %d: the tails are no longer one inserted word apart' % v)
        print('  related', a[:180])
        print('  this   ', b[:180])
        break
    if v % 10 == 0 or v < 4:
        print('visit %3d: this tail = the related tail with %s inserted %d cells after the cut' % (v, b[i:i + 4], i))
