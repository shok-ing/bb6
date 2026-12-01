"""Hybrid simulator with an adaptive cut.

Abstract stages 0..C-1, literal tape from pair C. If the literal side ever returns across the
cut in a non-standard way (contact disturbing the pairs near the cut), the bounce is
replayed with the cut moved DELTA pairs to the left: those stages are materialized as
literal a/b blocks. If the cut would drop below CMIN, the disturbance has reached the
bottom of the counter (wall reset territory) and the run stops with status RESET.

Clock is accumulated per bounce:
  dsteps = 1 + 26*floor((2+n)/2) + 26*dV - 4*(1 - dH - dDelta) + (inside - base[key])
"""
import numpy as np
from counter import stage_rule, FRESH, E, O0
from hybrid import literal_activation, NAMES, IDX

A_BITS = [0, 1, 0]
B_BITS = [0, 1, 1]


def pair_bits(states):
    out = []
    for s in states:
        out += (A_BITS if s >> 1 else B_BITS) + (A_BITS if s & 1 else B_BITS)
    return out


class Hybrid2:
    def __init__(self, C, right_bits, protocol, base, start_states=None, start_n=0,
                 start_steps=768762, delta=4, cmin=3, cap=1 << 18):
        self.C = C
        self.proto = protocol
        self.base = base
        self.delta = delta
        self.cmin = cmin
        self.tape = np.zeros(cap, dtype=np.uint8)
        self.tape[12:12 + len(right_bits)] = right_bits
        self.st = list(start_states) if start_states else ([3] + [FRESH] * (C - 1))
        self.n = start_n
        self.clock = start_steps
        self.cut_moves = []
        self.halt_info = None
        self.reset_info = None

    def _try_bounce(self, C, st, tape):
        """Run one bounce with cut C on copies. Returns (status, dclock, st, extra)."""
        n = self.n + 1
        b = 348 + n
        sig = E if b % 2 == 0 else O0
        bits0 = sum((s >> 1) + (s & 1) for s in st)
        old = (st[C - 2], st[C - 1])
        sig_at = None
        dV = 0
        j = 0
        while sig is not None and j < C:
            if j == C - 2:
                sig_at = sig
            st[j], sig = stage_rule(st[j], sig)
            j += 1
            dV += 1
        esc = sig if j == C else None
        dH = 1 if esc is not None else 0
        dDelta = sum((s >> 1) + (s & 1) for s in st) - bits0
        dclock = 1 + 26 * ((2 + n) // 2) + 26 * dV - 4 * (1 - dH - dDelta)
        key = (sig_at, old, esc, (st[C - 2], st[C - 1]))
        if sig_at is not None and key in self.proto:
            q_in, w_in, q_out, w_out = self.proto[key]
            tape[:12] = np.frombuffer(w_in.encode(), dtype=np.uint8) - 48
            code, head, state, steps = literal_activation(tape, 12, IDX[q_in], 10 ** 12)
            if code == 1:
                return 'HALT', dclock, st, (key, steps)
            if code != 0:
                raise RuntimeError('literal tape overflow')
            w_now = ''.join(map(str, tape[:12]))
            if NAMES[state] != q_out or w_now != w_out:
                return 'NONSTD', dclock, st, (key, NAMES[state], w_now)
            dclock += steps - self.base[key]
        elif sig_at is not None and esc is not None:
            return 'UNKNOWN', dclock, st, key
        return 'OK', dclock, st, None

    def _macro_bounce(self):
        """Full run-length literal mode: advance to the next bounce (or halt)."""
        t = self.macro
        s0 = t.steps
        guard = 0
        while True:
            if not t.step():
                self.n += 1
                res = t.halted
                self.halt_info = {'bounce_in_progress': self.n, 'cut': 'macro',
                                  'halt_steps': self.macro_base + t.steps if res[0] == 'HALT' else None,
                                  'macro_result': res}
                return 'HALT'
            if t.d == -1 and len(t.L) == 0 and t.q == 4:
                self.n += 1
                self.clock = self.macro_base + t.steps
                return 'OK'
            guard += 1
            if guard > 2 * 10 ** 7:
                raise RuntimeError('macro bounce runaway')

    def bounce(self):
        if getattr(self, 'macro', None) is not None:
            return self._macro_bounce()
        st_before = list(self.st)
        C = self.C
        tape_before = None
        while True:
            st = list(st_before)
            # only copy the tape if this bounce will activate the literal side; cheap test:
            # copying always is simplest and still fast enough at validation scale
            tape = self.tape.copy() if tape_before is None else tape_before.copy()
            if tape_before is None:
                tape_before = self.tape.copy()
            status, dclock, st, extra = self._try_bounce(C, st, tape)
            if status == 'NONSTD':
                newC = C - self.delta
                if newC < self.cmin:
                    # disturbance reached the bottom of the counter: continue exactly in full
                    # run-length literal mode from the configuration at the end of bounce n
                    from macro import bounce_tape
                    rb = tape_before[12:]
                    nz = np.nonzero(rb)[0]
                    rb = rb[:nz[-1] + 1] if len(nz) else rb[:0]
                    self.macro = bounce_tape(3 + self.n, st_before, rb)
                    self.macro_base = self.clock
                    self.cut_moves.append((self.n + 1, C, 'macro'))
                    self.reset_info = {'entered_macro_at_bounce': self.n + 1, 'cut': C, 'detail': extra}
                    return self._macro_bounce()
                # materialize stages newC..C-1 (their pre-bounce states) into the literal side
                shift = 6 * (C - newC)
                nt = np.zeros_like(tape_before)
                nt[12 + shift:] = tape_before[12:len(tape_before) - shift]
                nt[12:12 + shift] = pair_bits(st_before[newC:C])
                tape_before = nt
                st_before = st_before[:newC]
                self.cut_moves.append((self.n + 1, C, newC))
                C = newC
                continue
            if status == 'HALT':
                from macro import bounce_tape, run_to_halt
                rb = tape_before[12:]
                nz = np.nonzero(rb)[0]
                rb = rb[:nz[-1] + 1] if len(nz) else rb[:0]
                t = bounce_tape(3 + self.n, st_before, rb)
                res, partial = run_to_halt(t)
                self.n += 1
                self.halt_info = {'bounce_in_progress': self.n, 'key': extra[0], 'cut': C,
                                  'halt_steps': self.clock + partial if res and res[0] == 'HALT' else None,
                                  'macro_result': res}
                return 'HALT'
            if status == 'UNKNOWN':
                raise RuntimeError('unknown protocol key %r' % (extra,))
            self.C = C
            self.st = st
            self.tape = tape
            self.n += 1
            self.clock += dclock
            return 'OK'
