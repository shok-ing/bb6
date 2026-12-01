"""Contact hybrid with a fast counter underneath and re-abstraction of the cut.

Hybrid2 (abstract stages 0..C-1, literal tape from pair C) handles every bounce in Python.
Here a numba loop runs all bounces whose signal is absorbed below stage C-2 (they never touch
the literal side) and returns just before the next bounce that reaches stage C-2; that bounce
goes through Hybrid2's exact boundary protocol. The clock over the skipped stretch follows from
the per-bounce identity in closed form:
  sum dclock = nb + 26*(F(n1+2) - F(n0+2)) + 26*dV - 4*nb + 4*dbits,   F(M) = (M//2)*((M+1)//2)
(no signal escapes stage C-1 during a skipped bounce, so dH = 0).

Re-abstraction: after a standard bounce, leading literal pairs right of the cut that are valid
a/b pairs are read back into abstract stages (cut capped at cmax). The stage model is a local,
exact description of a/b pairs under standard sweeps, and every bounce that reaches the literal
side is still checked at the cut window, so this is exact; it only lets the cut return upward
after a disturbance has passed, instead of staying at its lowest point.
"""
import numpy as np
import numba as nb
import macro
from counter import stage_rule, E, O0, O1
from hybrid2 import Hybrid2

# Hybrid2 replays a halting bounce with the run-length simulator, which costs O(wall) macro steps
# (period-2 wall crossing). Cap it; FastHybrid then extrapolates from short walls instead.
_run_to_halt = macro.run_to_halt
macro.run_to_halt = lambda t, max_macro=200000: _run_to_halt(t, max_macro)

SIG = {O0: 0, O1: 1, E: 2, None: 3}
NS = np.zeros((4, 3), np.int8)
OUT = np.zeros((4, 3), np.int8)
for _s in range(4):
    for _c, _sg in enumerate([O0, O1, E]):
        _ns, _o = stage_rule(_s, _sg)
        NS[_s, _c] = _ns
        OUT[_s, _c] = SIG[_o]


@nb.njit(cache=True)
def advance(st, C, n, maxb, NS, OUT):
    """Run bounces n+1, n+2, ... on stages 0..C-1 while each bounce's signal is absorbed below
    stage C-2. Stops before (without applying) the first bounce whose signal reaches stage C-2,
    or after maxb bounces. Returns (bounces done, stage entries)."""
    lim = C - 2
    done = 0
    dv = 0
    while done < maxb:
        b = 348 + n + done + 1
        c0 = 2 if b % 2 == 0 else 0
        c = c0
        j = 0
        while c != 3 and j < lim:
            c = OUT[st[j], c]
            j += 1
        if c != 3:
            return done, dv
        c = c0
        j = 0
        while c != 3:
            s = st[j]
            st[j] = NS[s, c]
            c = OUT[s, c]
            j += 1
        dv += j
        done += 1
    return done, dv


@nb.njit(cache=True)
def _build_cycle(K, NS, OUT):
    """Stages 0..K-1 from the anchor (stage 0 = 3, others fresh) over one period of 4^K bounces.
    cyc[p] = packed states before bounce p+1 (2 bits per stage), cum[p] = stage entries of
    bounces 1..p, and the bounces whose signal leaves stage K-1 (position, signal code)."""
    P = 1 << (2 * K)
    st = np.full(K, 2, np.int8)
    st[0] = 3
    cyc = np.zeros(P, np.int32)
    cum = np.zeros(P + 1, np.int64)
    epos = np.zeros(P, np.int32)
    ecode = np.zeros(P, np.int8)
    ne = 0
    for p in range(P):
        packed = 0
        for j in range(K):
            packed |= np.int32(st[j]) << (2 * j)
        cyc[p] = packed
        c = 2 if (348 + p + 1) % 2 == 0 else 0
        j = 0
        while c != 3 and j < K:
            s = st[j]
            st[j] = NS[s, c]
            c = OUT[s, c]
            j += 1
        cum[p + 1] = cum[p] + j
        if c != 3:
            epos[ne] = p
            ecode[ne] = c
            ne += 1
    for j in range(K):
        if st[j] != (3 if j == 0 else 2):
            raise ValueError('low stages did not return')
    pos = np.full(2 * P, -1, np.int32)
    for p in range(P):
        pos[2 * cyc[p] + ((p + 1) & 1)] = p
    return cyc, cum, epos[:ne].copy(), ecode[:ne].copy(), pos


@nb.njit(cache=True)
def advance_cycle(st, C, n, maxb, K, cyc, cum, epos, ecode, pos, NS, OUT):
    """Same contract as advance(), with stages 0..K-1 taken from the precomputed cycle: only the
    bounces whose signal leaves stage K-1 are processed. Returns (done, dv, ok); ok = False means
    the low stages are not on the cycle (after a deep disturbance) and nothing was done."""
    P = cyc.shape[0]
    lim = C - 2
    if lim <= K:                      # cut too low for the cycle (st has fewer than K + 2 stages)
        return 0, 0, False
    packed = 0
    for j in range(K):
        packed |= np.int32(st[j]) << (2 * j)
    p = pos[2 * packed + ((n + 1) & 1)]
    if p < 0:
        return 0, 0, False
    nesc = epos.shape[0]
    ei = np.searchsorted(epos, p)
    done = 0
    dv = 0
    while True:
        if ei == nesc:
            q = epos[0] + P
            ei = 0
        else:
            q = epos[ei]
        skip = q - p
        rem = maxb - done
        if skip >= rem:                    # no escape before the bounce budget ends
            dv += (cum[min(p + rem, P)] - cum[p]) + (cum[p + rem - P] if p + rem > P else 0)
            done += rem
            p = (p + rem) % P
            break
        dv += (cum[min(q, P)] - cum[p]) + (cum[q - P] if q > P else 0)
        qq = q % P
        c = ecode[ei]
        j = K
        while c != 3 and j < lim:
            c = OUT[st[j], c]
            j += 1
        if c != 3:                          # this bounce reaches stage C-2: stop before it
            done += skip
            p = qq
            break
        c = ecode[ei]
        j = K
        while c != 3:
            s = st[j]
            st[j] = NS[s, c]
            c = OUT[s, c]
            j += 1
        dv += j
        done += skip + 1
        p = (qq + 1) % P
        ei += 1
        if p == 0:
            ei = 0
    packed = cyc[p]
    for j in range(K):
        st[j] = (packed >> (2 * j)) & 3
    return done, dv, True


_CYCLE = {}


def low_cycle(K):
    if K not in _CYCLE:
        _CYCLE[K] = _build_cycle(K, NS, OUT)
    return _CYCLE[K]


def halt_partial(wall, st, rb, w_small=10):
    """Steps from the start of the halting bounce to the halt. The head crosses the wall b^wall
    with a period-2 pattern, so the run-length replay costs O(wall); instead replay with three
    short walls of the same parity, check that the cost is linear, and extrapolate exactly."""
    from macro import bounce_tape, run_to_halt
    r = wall % 2
    if wall <= r + w_small + 4:
        res, p = run_to_halt(bounce_tape(wall, st, rb))
        return p if res and res[0] == 'HALT' else None
    vals = []
    for k in range(3):
        res, p = run_to_halt(bounce_tape(r + w_small + 2 * k, st, rb))
        if not res or res[0] != 'HALT':
            return None
        vals.append(p)
    d = vals[1] - vals[0]
    if vals[2] - vals[1] != d:
        return None
    return vals[0] + (wall - (r + w_small)) // 2 * d


def F(M):
    return (M // 2) * ((M + 1) // 2)


def bits(states):
    return sum((s >> 1) + (s & 1) for s in states)


class FastHybrid(Hybrid2):
    def __init__(self, *args, cmax=None, reup=True, reup_margin=2, K=12, **kw):
        super().__init__(*args, **kw)
        self.cmax = cmax if cmax is not None else self.C
        self.reup = reup
        self.reup_margin = reup_margin
        self.min_cut = self.C
        self.activations = 0
        self.reups = []          # (bounce, old cut, new cut)
        self.K = K
        self.cycle = low_cycle(K) if K else None
        self.slow_bounces = 0    # bounces run by the plain loop (low stages off the cycle)
        self.at_cut = {}         # bounces spent at each cut

    def _valid_pairs(self, limit):
        t = self.tape
        m = 0
        while m < limit:
            p = 12 + 6 * m
            if not (t[p] == 0 and t[p + 1] == 1 and t[p + 3] == 0 and t[p + 4] == 1):
                break
            m += 1
        return m

    def reabstract(self):
        if self.C >= self.cmax or getattr(self, 'macro', None) is not None:
            return
        m = self._valid_pairs(self.cmax - self.C + self.reup_margin) - self.reup_margin
        m = min(m, self.cmax - self.C)
        if m <= 0:
            return
        t = self.tape
        new = []
        for i in range(m):
            p = 12 + 6 * i
            new.append(2 * (1 - int(t[p + 2])) + (1 - int(t[p + 5])))   # a = 010 -> 1, b = 011 -> 0
        sh = 6 * m
        nt = np.zeros_like(t)
        nt[:12] = t[:12]
        nt[12:len(t) - sh] = t[12 + sh:]
        self.tape = nt
        self.st = self.st + new
        self.reups.append((self.n, self.C, self.C + m))
        self.C += m

    def run(self, maxn):
        """Advance to bounce maxn or to the outcome. Returns 'HALT', 'MACRO' (cut fell below
        cmin: run-length mode, the bottom-of-counter case) or 'CAP'."""
        while self.n < maxn:
            if getattr(self, 'macro', None) is not None:
                return 'MACRO'
            arr = np.array(self.st, dtype=np.int8)
            b0 = bits(self.st)
            ok = False
            if self.cycle is not None:
                # the kernels use only the parity of the bounce count; passing n itself breaks above
                # 2^63 (numba types it uint64 and the parity arithmetic goes to float) and fails above 2^64
                done, dv, ok = advance_cycle(arr, self.C, self.n % 2, maxn - self.n, self.K, *self.cycle, NS, OUT)
            if not ok:
                done, dv = advance(arr, self.C, self.n % 2, maxn - self.n, NS, OUT)
                self.slow_bounces += done
            if done:
                self.at_cut[self.C] = self.at_cut.get(self.C, 0) + done
                n0, n1 = self.n, self.n + done
                st = arr.tolist()
                self.clock += done + 26 * (F(n1 + 2) - F(n0 + 2)) + 26 * int(dv) - 4 * done + 4 * (bits(st) - b0)
                self.st = st
                self.n = n1
            if self.n >= maxn:
                break
            self.activations += 1
            self.at_cut[self.C] = self.at_cut.get(self.C, 0) + 1
            st_snap, tape_snap, clock_snap, n_snap = list(self.st), self.tape.copy(), self.clock, self.n
            r = self.bounce()
            self.min_cut = min(self.min_cut, self.C)
            if r == 'HALT':
                if self.halt_info.get('halt_steps') is None and self.halt_info.get('cut') != 'macro':
                    nz = np.nonzero(tape_snap[12:])[0]
                    rb = tape_snap[12:12 + nz[-1] + 1] if len(nz) else tape_snap[12:12]
                    part = halt_partial(3 + n_snap, st_snap, rb)
                    if part is not None:
                        self.halt_info['halt_steps'] = clock_snap + part
                        self.halt_info['partial_by'] = 'extrapolated'
                return 'HALT'
            if self.reup:
                self.reabstract()
        return 'CAP'
