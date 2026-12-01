"""Hybrid simulator: abstract counter stages 0..C-1, literal tape from pair C rightward.

Boundary protocol (learned, deterministic): when the forward sweep first reaches cell X
(first cell of pair C) in a bounce, the 12 cells left of X and the head state are a fixed
function of key = (signal entering stage C-2, old states of stages C-2, C-1). We write that
window, run the literal machine on [X-12, inf) until the head reaches X-13, and check that
the exit state and window match the regular protocol. A mismatch means the right side sent
something non-standard to the left (contact propagating into the counter).

Clock: steps(n) = 768762 + n + 26*(W+V) - 4*Saa + sum(inside - base[key]), with V, Delta
counted over stages < C and H = signals escaping stage C-1; base[key] is calibrated.
"""
import sys
import numpy as np
import numba as nb
from literal import NEXT, WRITE, MOVE
from counter import stage_rule, FRESH, E, O0, O1

NAMES = 'ABCDEF'
IDX = {c: i for i, c in enumerate(NAMES)}


@nb.njit(cache=True)
def literal_activation(tape, head, state, maxsteps):
    """Run on local tape until head < 0 (left the window) or halt.
    Returns (code, head, state, steps). code 0 left, 1 halt, 2 overflow."""
    steps = 0
    n = tape.shape[0]
    while True:
        sym = tape[head]
        nxt = NEXT[state, sym]
        if nxt == -1:
            return 1, head, state, steps
        tape[head] = WRITE[state, sym]
        head += MOVE[state, sym]
        state = nxt
        steps += 1
        if head < 0:
            return 0, head, state, steps
        if head >= n - 1 or steps >= maxsteps:
            return 2, head, state, steps


class Hybrid:
    def __init__(self, C, right_bits, protocol, base=None, start_states=None):
        """right_bits: literal content from cell X (pair C) rightward."""
        self.C = C
        self.proto = protocol
        self.base = base or {}
        cap = max(1 << 16, 4 * len(right_bits))
        self.tape = np.zeros(cap, dtype=np.uint8)   # local index 0 = cell X-12
        self.tape[12:12 + len(right_bits)] = right_bits
        self.st = list(start_states) if start_states else ([3] + [FRESH] * (C - 1))
        self.n = 0
        self.V = 0; self.H = 0
        self.bits0 = self._bits()
        self.corr = 0
        self.inside_by_key = {}
        self.halted = False
        self.nonstandard = None
        self.unknown_key = None

    def _bits(self):
        return sum((s >> 1) + (s & 1) for s in self.st)

    def bounce(self):
        """Advance one bounce. Returns 0 ok, 1 halt, 2 nonstandard exit, 3 unknown key."""
        steps_before = self.steps()
        st_before = list(self.st)
        self.n += 1
        b = 348 + self.n
        sig = E if b % 2 == 0 else O0
        C = self.C
        old = (self.st[C - 2], self.st[C - 1])
        sig_at = None
        j = 0
        while sig is not None and j < C:
            if j == C - 2:
                sig_at = sig
            self.st[j], sig = stage_rule(self.st[j], sig)
            j += 1
            self.V += 1
        esc = sig if j == C else None
        if esc is not None:
            self.H += 1
        key = (sig_at, old, esc, (self.st[C - 2], self.st[C - 1]))
        self.last_act = None
        if sig_at is not None and key in self.proto:
            q_in, w_in, q_out, w_out = self.proto[key]
            right_before = self.tape[12:].copy()
            self.tape[:12] = np.frombuffer(w_in.encode(), dtype=np.uint8) - 48
            code, head, state, steps = literal_activation(self.tape, 12, IDX[q_in], 10 ** 12)
            if code == 1:
                self.halted = True
                # exact step count: replay the whole halting bounce with the run-length
                # simulator from the configuration at the end of the previous bounce
                from macro import bounce_tape, run_to_halt
                nz = np.nonzero(right_before)[0]
                rb = right_before[:nz[-1] + 1] if len(nz) else right_before[:0]
                t = bounce_tape(3 + (self.n - 1), st_before, rb)
                res, partial = run_to_halt(t)
                self.halt_info = {'bounce_in_progress': self.n, 'key': key,
                                  'halt_steps': steps_before + partial if res and res[0] == 'HALT' else None,
                                  'macro_result': res}
                return 1
            if code != 0:
                raise RuntimeError('tape overflow')
            w_now = ''.join(map(str, self.tape[:12]))
            if NAMES[state] != q_out or w_now != w_out:
                self.nonstandard = (self.n, key, NAMES[state], w_now, q_out, w_out)
                return 2
            self.corr += steps - self.base.get(key, 0)
            self.last_act = (key, steps)
        elif sig_at is not None and esc is not None:
            self.unknown_key = (self.n, key)
            return 3
        return 0

    def steps(self):
        n = self.n
        m, r = divmod(n, 2)
        W = m * (m + 2) + (m + 1 if r else 0)
        Delta = self._bits() - self.bits0
        Saa = n - self.H - Delta
        return 768762 + n + 26 * (W + self.V) - 4 * Saa + self.corr

    def right_string(self):
        t = self.tape[12:]
        nz = np.nonzero(t)[0]
        return ''.join(map(str, t[:nz[-1] + 1])) if len(nz) else ''


def anchor_right_bits(C):
    """Literal content from pair C rightward at the anchor (real machine)."""
    from literal import run
    status, steps, bounces, head, tape, rs, rh, rr, off = run(348, 1 << 22, 1)
    X = -1032 + 6 * C
    t = tape[X + off:]
    nz = np.nonzero(t)[0]
    return t[:nz[-1] + 1].copy()


if __name__ == '__main__':
    # validation against the literal machine in the regular regime: the right side and the step
    # count, and the regular-case step counts of protocol.json recomputed (python hybrid.py C N)
    from verify_counter import run_win
    C = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    from stream_hybrid import load_protocol
    proto, base_json = load_protocol()
    halted, nb_, snaps, lit_steps, heads = run_win(348 + N, 1 << 24, 348, -1032 + 6 * C, 1200)
    hy = Hybrid(C, anchor_right_bits(C), proto)
    for n in range(1, N + 1):
        code = hy.bounce()
        if code != 0:
            print('stopped at bounce', 348 + n, 'code', code, hy.nonstandard, hy.unknown_key)
            break
        # literal right side must match
        if not np.array_equal(hy.tape[12:12 + 1188], snaps[n][:1188]):
            print('right side mismatch at bounce', 348 + n)
            break
    else:
        print('right side matches literal at all %d bounces' % N)
    # calibrate base[key]: residual = literal_steps - formula_without_corr must equal
    # sum over activations of (inside - base[key]).  Solve per key from first occurrences.
    hy2 = Hybrid(C, anchor_right_bits(C), proto)
    base = {}
    ok = True
    cum = 0
    for n in range(1, N + 1):
        hy2.bounce()
        target = int(lit_steps[n]) - (hy2.steps() - hy2.corr)
        need = target - cum
        if hy2.last_act is None:
            if need != 0:
                ok = False
                print('clock residual mismatch (no activation) at bounce', 348 + n, need)
                break
            continue
        k, s = hy2.last_act
        if k not in base:
            base[k] = s - need
        elif s - base[k] != need:
            ok = False
            print('clock residual mismatch at bounce', 348 + n, 'key', k, need, s - base[k])
            break
        cum += s - base[k]
    print('calibrated base for %d keys; clock exact over %d bounces: %s' % (len(base), N, ok))
    print('equal to base_steps in protocol.json for those keys: %s' % all(base_json[k] == v for k, v in base.items()))
