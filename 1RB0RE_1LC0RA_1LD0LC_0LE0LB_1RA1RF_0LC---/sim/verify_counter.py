"""Check the stage model against the literal machine, bounce by bounce.

At bounce 348+n the tape from the head is 0 b^(3+n) [pairs...], so the counter's first
pair always starts at absolute cell -1032. We snapshot a fixed window there."""
import sys, time
import numpy as np
import numba as nb
from literal import NEXT, WRITE, MOVE
from counter import stage_rule, FRESH, E, O0

WIN = 1400
CSTART = -1032


@nb.njit(cache=True)
def run_win(max_bounces, tape_len, snap_from, cstart, win):
    tape = np.zeros(tape_len, dtype=np.uint8)
    off = tape_len // 2
    head = 0; state = 0; leftmost = 0; steps = 0; bounces = 0
    nsnap = max_bounces - snap_from + 1
    snaps = np.zeros((nsnap, win), dtype=np.uint8)
    st = np.zeros(nsnap, dtype=np.int64)
    hd = np.zeros(nsnap, dtype=np.int64)
    halted = 0
    while True:
        sym = tape[head + off]
        nxt = NEXT[state, sym]
        if nxt == -1:
            halted = 1
            return halted, bounces, snaps, st, hd
        tape[head + off] = WRITE[state, sym]
        head += MOVE[state, sym]
        state = nxt
        steps += 1
        if head < leftmost:
            leftmost = head
            if state == 4:
                bounces += 1
                if bounces >= snap_from:
                    i = bounces - snap_from
                    snaps[i, :] = tape[cstart + off: cstart + off + win]
                    st[i] = steps; hd[i] = head
                if bounces >= max_bounces:
                    return halted, bounces, snaps, st, hd


def pairs_of(bits):
    """Decode 6-bit groups into stage states; stop at first non-(a|b) block."""
    out = []
    for i in range(0, len(bits) - 5, 6):
        blk1 = tuple(bits[i:i + 3]); blk2 = tuple(bits[i + 3:i + 6])
        def d(b):
            if b == (0, 1, 0): return 1
            if b == (0, 1, 1): return 0
            return None
        x, y = d(blk1), d(blk2)
        if x is None or y is None:
            break
        out.append(2 * x + y)
    return out


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    t0 = time.time()
    halted, nb_, snaps, steps, heads = run_win(348 + N, 1 << 24, 348, CSTART, WIN)
    print('literal done in %.1fs, halted=%d bounces=%d' % (time.time() - t0, halted, nb_))
    st = [FRESH] * 200
    st[0] = 3
    visits = []
    worst_margin = 10 ** 9
    for n in range(0, N + 1):
        b = 348 + n
        if n > 0:
            sig = E if b % 2 == 0 else O0
            j = 0
            while sig is not None and j < 200:
                st[j], sig = stage_rule(st[j], sig)
                j += 1
            if sig is not None:
                visits.append(b)
        phys = pairs_of(snaps[n])
        active = max(i for i in range(200) if st[i] != FRESH) + 1
        # first mismatch between physical pairs and model
        mm = None
        for i in range(len(phys)):
            if phys[i] != st[i]:
                mm = i; break
        if mm is None:
            mm = len(phys)
        margin = mm - active
        worst_margin = min(worst_margin, margin)
        if margin < 3:
            print('bounce', b, 'active', active, 'first mismatch at pair', mm, 'margin', margin)
            break
        if n % max(1, N // 20) == 0 or (visits and visits[-1] == b):
            print('bounce %d active=%d agree_through=%d fuel_margin=%d steps=%d head=%d%s' % (
                b, active, mm, margin, steps[n], heads[n], '  VISIT' if visits and visits[-1] == b else ''))
    print('visits:', visits)
    print('worst margin', worst_margin)
