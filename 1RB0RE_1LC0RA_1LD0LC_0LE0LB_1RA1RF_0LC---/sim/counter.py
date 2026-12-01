"""Stage (counter) model from the guide, sections 3-4.

Stage state (x, y) encoded as s = 2*x + y.  Signals: 'E', 'O0', 'O1'; None = stop.
"""

E, O0, O1 = 'E', '0', '1'


def stage_rule(s, sig):
    """Return (new_state, emitted_signal_or_None)."""
    x, y = s >> 1, s & 1
    if sig == E:
        if x == 1:
            ny = 1 - y
            return (2 * x + ny, E if y == 1 else None)
        return (s, E)
    if sig == O0:
        return (s, O1 if y == 1 else O0)
    # O1
    nx = 1 - x
    if x == 1:
        return (2 * nx + y, O1 if y == 1 else O0)
    return (2 * nx + y, None)


FRESH = 2  # (1,0)


def build_words(kmax):
    """W[k] = list of signals emitted by first k stages over one period (4^k bounces).
    Also returns, for each k, the chunk structure: list of 4 chunk words (outputs of
    stage k-1 on each of the 4 copies of W[k-1])."""
    W = {1: [O1, E, O0]}
    chunks = {}
    for k in range(2, kmax + 1):
        s = FRESH
        out = []
        ch = []
        for c in range(4):
            cw = []
            for sig in W[k - 1]:
                s, o = stage_rule(s, sig)
                if o is not None:
                    cw.append(o)
            ch.append(cw)
            out.extend(cw)
        assert s == FRESH
        W[k] = out
        chunks[k] = ch
    return W, chunks


def run_counter(nbounces, nstages=200, start_bounce=348):
    """Literal stage simulation from the anchor. Yields per-bounce info:
    (absolute_bounce, depth_reached, escaped_signal_or_None, stages_snapshot_fn)."""
    st = [FRESH] * nstages
    st[0] = 3  # (1,1)
    for n in range(1, nbounces + 1):
        b = start_bounce + n
        sig = E if b % 2 == 0 else O0
        j = 0
        while sig is not None and j < nstages:
            st[j], sig = stage_rule(st[j], sig)
            j += 1
        yield b, j, sig, st


if __name__ == '__main__':
    W, chunks = build_words(14)
    for k in range(1, 15):
        print(k, len(W[k]), 3 ** k)
    print('W2', ''.join(W[2]))
