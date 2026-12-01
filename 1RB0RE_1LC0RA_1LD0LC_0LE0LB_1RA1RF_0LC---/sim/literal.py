"""Literal (step-by-step) simulator of the six-state machine, used as ground truth.

Machine (from the guide):
    A: 1RB 0RE   B: 1LC 0RA   C: 1LD 0LC
    D: 0LE 0LB   E: 1RA 1RF   F: 0LC HALT
A bounce = arrival in state E on a cell left of every previously visited cell.
"""
import numpy as np
import numba as nb

A, B, C, D, E, F = range(6)
HALT = -1
# table[state, symbol] = (write, move, next)
WRITE = np.array([[1, 0], [1, 0], [1, 0], [0, 0], [1, 1], [0, 0]], dtype=np.int8)
MOVE = np.array([[1, 1], [-1, 1], [-1, -1], [-1, -1], [1, 1], [-1, 0]], dtype=np.int8)
NEXT = np.array([[B, E], [C, A], [D, C], [E, B], [A, F], [C, HALT]], dtype=np.int8)


@nb.njit(cache=True)
def run(max_bounces, tape_len, rec_every):
    tape = np.zeros(tape_len, dtype=np.uint8)
    off = tape_len // 2
    head = 0
    state = 0
    leftmost = 0
    steps = 0
    bounces = 0
    rightmost = 0
    nrec = max_bounces // rec_every + 1
    rec_steps = np.zeros(nrec, dtype=np.int64)
    rec_head = np.zeros(nrec, dtype=np.int64)
    rec_right = np.zeros(nrec, dtype=np.int64)
    while True:
        sym = tape[head + off]
        nxt = NEXT[state, sym]
        if nxt == -1:
            return 1, steps, bounces, head, tape, rec_steps, rec_head, rec_right, off
        tape[head + off] = WRITE[state, sym]
        head += MOVE[state, sym]
        state = nxt
        steps += 1
        if head > rightmost:
            rightmost = head
        if head < leftmost:
            leftmost = head
            if state == 4:
                bounces += 1
                if bounces % rec_every == 0:
                    i = bounces // rec_every
                    rec_steps[i] = steps
                    rec_head[i] = head
                    rec_right[i] = rightmost
                if bounces >= max_bounces:
                    return 0, steps, bounces, head, tape, rec_steps, rec_head, rec_right, off
        if head + off <= 0 or head + off >= tape_len - 1:
            return 2, steps, bounces, head, tape, rec_steps, rec_head, rec_right, off


def tape_from_head(tape, off, head, rightmost_nonzero=None):
    t = tape[head + off:]
    nz = np.nonzero(t)[0]
    end = nz[-1] + 1 if len(nz) else 0
    return ''.join(map(str, t[:end]))


if __name__ == '__main__':
    import sys
    nb_ = int(sys.argv[1]) if len(sys.argv) > 1 else 348
    status, steps, bounces, head, tape, rs, rh, rr, off = run(nb_, 1 << 22, 1)
    print('status', status, 'steps', steps, 'bounces', bounces, 'head', head)
    s = tape_from_head(tape, off, head)
    print('tape len from head:', len(s))
    print(s[:200])
