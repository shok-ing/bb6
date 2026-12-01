"""Contact hybrid on top of the GPU counter (gpu/engine5 --stream).

The GPU engine runs stages 0..S0-1 (stored base word W(B) plus G = S0 - B kernel stages) and
streams, period by period, every signal that enters stage S0. StreamHybrid runs the abstract
stages S0..C-1 and the literal side from pair C (the boundary protocol, cut moves and
re-abstraction of hybrid2.py / contact_fast.py), driven by that stream.

No bounce index is attached to a streamed signal, and none is needed until the end: the clock
identity is a sum of per-bounce terms, so it is accumulated from period totals (GPU) and
per-signal totals (CPU). When the hybrid halts, or needs its cut below S0 + 2 ("DEEP"), during a
period of W(B), that period is run again as 256 periods of W(B-4) to find the sub-period, down
to W(16); a window of 4^16 bounces is then finished by contact_fast.FastHybrid at bounce level,
which gives the exact halting bounce and step count, and handles deep disturbances. After a
deep disturbance the run climbs back to the larger bases at the next aligned boundary.
"""
import copy, os, pickle, struct, subprocess, sys, time
import numpy as np
import numba as nb
from counter import stage_rule, E, O0, O1
from hybrid import literal_activation, NAMES, IDX
from hybrid2 import pair_bits
from contact_fast import NS, OUT, F, bits, FastHybrid, low_cycle, advance_cycle

HERE = os.path.dirname(os.path.abspath(__file__))
GPU = os.path.join(os.path.dirname(HERE), 'gpu')       # engines, base words and tables (../gpu)


def load_protocol():
    """The boundary rules at the cut (protocol.json): (window table, regular-case steps), keyed by
    (signal into stage C-2, states of C-2 and C-1 before, signal leaving C-1 or None, states after)."""
    import json
    rows = json.load(open(os.path.join(HERE, 'protocol.json')))['rows']
    key = lambda k: (k[0], tuple(k[1]), k[2], tuple(k[3]))
    return ({key(r['key']): tuple(r['window']) for r in rows}, {key(r['key']): r['base_steps'] for r in rows})


# the engine binary: engine5.exe on Windows, engine5 on Linux (BB6_ENGINE overrides)
ENGINE = os.path.abspath(os.environ.get('BB6_ENGINE') or os.path.join(GPU, 'engine5.exe' if os.name == 'nt' else 'engine5'))
# the top level of the run (the stored base depth of ordinary periods): 24, or 25 with the split
# W25 base (engine7 --slice); BB6_TOP sets it
TOP_B = int(os.environ.get('BB6_TOP', '24'))
# extra engine flags for the top-level runs (the fast path), after the defaults so they override
# them, e.g. BB6_ENGINE=.../engine7 with BB6_ENGINE_ARGS='--gpus 4 --slice' at BB6_TOP=25; the
# lower levels of a descent do not get them
ENGINE_ARGS = os.environ.get('BB6_ENGINE_ARGS', '').split()
CODE2SIG = {0: O0, 1: O1, 2: E}
MAGIC = 0x4D41455254534242
BASES = {
    25: ['--base-walk', 'W25.walk', '--walk-half', '564859072962', '--kc', '8', '--GT', '524288',
         '--table', 't25g19', '--fast-tiles', '262144'],
    24: ['--base-walk', 'W24.walk', '--walk-half', '188286357654', '--kc', '6', '--GT', '524288',
         '--table', 't24g19', '--fast-tiles', '262144'],
    20: ['--base-walk', 'W20.walk', '--walk-half', '2324522934'],
    16: ['--base-codes', 'W16.bin'],
}
# smaller base words with their own tables, for checking on cards with less memory (about 13 GB in
# use with W(23): 16 GB cards; about 6 GB with W(22): 8 GB cards); the run and its descents use BASES only
LOW_BASES = {
    23: ['--base-walk', 'W23.walk', '--walk-half', '62762119218', '--kc', '6', '--GT', '524288',
         '--table', 't23g19', '--fast-tiles', '131072'],
    22: ['--base-walk', 'W22.walk', '--walk-half', '20920706406', '--kc', '6', '--GT', '524288',
         '--table', 't22g19', '--fast-tiles', '65536'],
}


def table_level(B):
    """Levels whose engine runs use summary tables, so that the period index (its class) matters."""
    return '--table' in (BASES.get(B) or LOW_BASES.get(B, []))


def level_below(B):
    return max(k for k in BASES if k < B)


def level_above(B, top):
    return min(k for k in set(BASES) | ({top} & set(LOW_BASES)) if B < k <= top)


def closed_entries(B):
    """Entries into stages 0..B during one period of 4^B bounces of the undisturbed counter."""
    return sum(3 ** k * 4 ** (B - k) for k in range(B + 1))


@nb.njit(cache=True)
def quiet(codes, i0, st, lim, NS, OUT):
    """Run signals codes[i0:] (entering the first abstract stage) while each is absorbed below
    relative stage lim (= C-2-S0). Stops before (without applying) the first signal that reaches
    stage lim. Returns (its index or len(codes), stage entries)."""
    n = codes.shape[0]
    i = i0
    dv = 0
    while i < n:
        c = codes[i]
        j = 0
        while c != 3 and j < lim:
            c = OUT[st[j], c]
            j += 1
        if c != 3:
            return i, dv
        c = codes[i]
        j = 0
        while c != 3:
            s = st[j]
            st[j] = NS[s, c]
            c = OUT[s, c]
            j += 1
        dv += j
        i += 1
    return i, dv


class StreamHybrid:
    def __init__(self, S0, C, st, tape, proto, base, cmax, delta=4, reup_margin=2):
        self.S0, self.C, self.cmax, self.delta, self.reup_margin = S0, C, cmax, delta, reup_margin
        self.st = list(st)                        # stages S0..C-1
        self.tape = np.array(tape, dtype=np.uint8)
        self.proto, self.base = proto, base
        self.V = 0          # entries into abstract CPU stages S0..C-1
        self.H = 0          # signals escaping stage C-1
        self.dbits = 0      # sum of per-signal bit changes of the abstract CPU stages
        self.corr = 0       # sum of (literal steps - base[key]) over activations
        self.min_cut = C
        self.cut_moves, self.reups = [], []
        self.activations = 0
        self.status, self.info = None, None
        # clock base: steps clock0 after n0 bounces, with bits_ref bits in stages 0..S0-1 then
        self.n0, self.clock0, self.bits_ref = 0, 768762, S0 + 1

    def snapshot(self):
        d = {k: v for k, v in self.__dict__.items() if k not in ('proto', 'base')}
        return copy.deepcopy(d)

    @classmethod
    def restore(cls, snap, proto, base):
        h = cls.__new__(cls)
        h.__dict__.update(copy.deepcopy(snap))
        h.proto, h.base = proto, base
        return h

    # one activation: same logic as Hybrid2._try_bounce / bounce, starting at stage S0
    def _try(self, C, st, tape, sig):
        S0 = self.S0
        b0 = bits(st)
        old = (st[C - 2 - S0], st[C - 1 - S0])
        sig_at, dV, j = None, 0, S0
        while sig is not None and j < C:
            if j == C - 2:
                sig_at = sig
            st[j - S0], sig = stage_rule(st[j - S0], sig)
            j += 1
            dV += 1
        esc = sig if j == C else None
        dH = 1 if esc is not None else 0
        dD = bits(st) - b0
        key = (sig_at, old, esc, (st[C - 2 - S0], st[C - 1 - S0]))
        corr = 0
        if sig_at is not None and key in self.proto:
            q_in, w_in, q_out, w_out = self.proto[key]
            tape[:12] = np.frombuffer(w_in.encode(), dtype=np.uint8) - 48
            code, head, state, steps = literal_activation(tape, 12, IDX[q_in], 10 ** 12)
            if code == 1:
                return 'HALT', key, st
            if code != 0:
                raise RuntimeError('literal tape overflow')
            w_now = ''.join(map(str, tape[:12]))
            if NAMES[state] != q_out or w_now != w_out:
                return 'NONSTD', key, st
            corr = steps - self.base[key]
        elif sig_at is not None and esc is not None:
            raise RuntimeError('unknown protocol key %r' % (key,))
        return 'OK', (dV, dH, dD, corr), st

    def event(self, sig, where):
        st_before, C = list(self.st), self.C
        tape_before = self.tape.copy()
        S0 = self.S0
        while True:
            st, tape = list(st_before), tape_before.copy()
            status, extra, st = self._try(C, st, tape, sig)
            if status == 'NONSTD':
                newC = C - self.delta
                if newC < S0 + 2:
                    self.info = dict(where=where, cut=C, needed=newC)
                    return 'DEEP'
                shift = 6 * (C - newC)
                nt = np.zeros_like(tape_before)
                nt[12 + shift:] = tape_before[12:len(tape_before) - shift]
                nt[12:12 + shift] = pair_bits(st_before[newC - S0:C - S0])
                tape_before, st_before = nt, st_before[:newC - S0]
                self.cut_moves.append((where, C, newC))
                C = newC
                continue
            if status == 'HALT':
                self.info = dict(where=where, key=extra, cut=C)
                return 'HALT'
            dV, dH, dD, corr = extra
            self.C, self.st, self.tape = C, st, tape
            self.V += dV; self.H += dH; self.dbits += dD; self.corr += corr
            self.activations += 1
            self.min_cut = min(self.min_cut, C)
            self.reabstract(where)
            return 'OK'

    def reabstract(self, where):
        if self.C >= self.cmax:
            return
        t, lim, m = self.tape, self.cmax - self.C + self.reup_margin, 0
        while m < lim:
            p = 12 + 6 * m
            if not (t[p] == 0 and t[p + 1] == 1 and t[p + 3] == 0 and t[p + 4] == 1):
                break
            m += 1
        m = min(m - self.reup_margin, self.cmax - self.C)
        if m <= 0:
            return
        new = [2 * (1 - int(t[12 + 6 * i + 2])) + (1 - int(t[12 + 6 * i + 5])) for i in range(m)]
        sh = 6 * m
        nt = np.zeros_like(t)
        nt[:12] = t[:12]
        nt[12:len(t) - sh] = t[12 + sh:]
        self.tape = nt
        self.st = self.st + new
        self.reups.append((where, self.C, self.C + m))
        self.C += m

    def process(self, codes, where):
        """Feed one period's signals. Returns 'OK', 'HALT' or 'DEEP' (then info['index'] is the
        signal's index in this period)."""
        arr = np.array(self.st, dtype=np.int8)
        i, n = 0, len(codes)
        while i < n:
            b0 = bits(self.st)
            i2, dv = quiet(codes, i, arr, self.C - 2 - self.S0, NS, OUT)
            self.st = arr.tolist()
            self.V += int(dv)
            self.dbits += bits(self.st) - b0
            if i2 >= n:
                break
            r = self.event(CODE2SIG[int(codes[i2])], (where, i2))
            if r != 'OK':
                self.status = r
                self.info['index'] = i2
                return r
            arr = np.array(self.st, dtype=np.int8)
            i = i2 + 1
        return 'OK'

    def clock(self, n, V_low, bits_low):
        """Steps after n bounces (at a period boundary), from the clock identity summed over the
        bounces since n0: V_low = entries into stages 0..S0-1 since n0, bits_low = their bits now."""
        return (self.clock0 - 3 * (n - self.n0) + 26 * (F(n + 2) - F(self.n0 + 2)) + 26 * (V_low + self.V)
                + 4 * (self.H + bits_low - self.bits_ref + self.dbits) + self.corr)


# ------------------------------------------------------------------------------------ engine
def write_state(path, B, gpu, next_period=0):
    with open(path, 'w') as f:
        f.write('%d %d %d 0 0 0 0 160\n' % (B, len(gpu), next_period))
        f.write(' '.join(map(str, gpu)) + '\n')


def engine_records(B, gpu, periods, start_period=0, tag='run', extra=()):
    """Run engine5 at base depth B from GPU stage states `gpu` (stages B..S0-1) and yield
    (period, codes, v_delta, gpu_states_after) per period."""
    G = len(gpu)
    sp = os.path.join(GPU, 'sh_%s_state.txt' % tag)
    write_state(sp, B, gpu, start_period)
    cmd = [ENGINE] + (BASES.get(B) or LOW_BASES[B]) + [
        '--B', str(B), '--G', str(G), '--F', '12', '--S', '1', '--clock-cut', '160',
        '--periods', str(periods), '--state-in', sp, '--stream'] + list(extra) + (ENGINE_ARGS if B == TOP_B else [])
    log = open(os.path.join(GPU, 'sh_%s_engine.log' % tag), 'w')
    proc = subprocess.Popen(cmd, cwd=GPU, stdout=subprocess.PIPE, stderr=log, bufsize=1 << 20)
    v_prev = 0
    got = 0

    def fail(msg):
        proc.kill()
        proc.wait()
        log.close()
        tail = open(os.path.join(GPU, 'sh_%s_engine.log' % tag)).read()[-600:]
        raise RuntimeError('%s (engine exit %s): %s' % (msg, proc.returncode, tail))

    try:
        while True:
            hdr = proc.stdout.read(36)
            if len(hdr) == 0:
                break
            # a record is used only once all of it has arrived: a partial record means the engine
            # died mid-write, and must not reach the hybrid (or a checkpoint)
            if len(hdr) < 36:
                fail('truncated stream record header (%d of 36 bytes)' % len(hdr))
            magic, p, nev, vcum, g = struct.unpack('<qqqqi', hdr)
            if magic != MAGIC or g != G or nev < 0:
                fail('bad stream record (magic %x, G %d, events %d)' % (magic, g, nev))
            sb = proc.stdout.read(G)
            if len(sb) < G:
                fail('truncated stream record: %d of %d state bytes' % (len(sb), G))
            cb = proc.stdout.read(nev) if nev else b''
            if len(cb) < nev:
                fail('truncated stream record: %d of %d event bytes' % (len(cb), nev))
            codes = np.frombuffer(cb, dtype=np.uint8) if nev else np.zeros(0, np.uint8)
            yield p, codes, vcum - v_prev, list(sb)
            v_prev = vcum
            got += 1
        rc = proc.wait()
        if rc != 0:
            log.close()
            tail = open(os.path.join(GPU, 'sh_%s_engine.log' % tag)).read()[-600:]
            raise RuntimeError('engine5 exited with %d: %s' % (rc, tail))
        if got != periods:
            log.close()
            raise RuntimeError('engine5 ended after %d of %d periods' % (got, periods))
    finally:
        if proc.poll() is None:
            proc.kill()
        proc.wait()
        if not log.closed:
            log.close()


@nb.njit(cache=True)
def align16(st16, n, cyc, cum, epos, ecode, pos, NS, OUT):
    """Bounces from bounce count n until stages 0..15 (st16) are at the anchor state [3, 2, ...]:
    stages 0..11 through the 12-stage cycle, stages 12..15 explicitly. -1 if off the cycle."""
    P = cyc.shape[0]
    packed = 0
    for j in range(12):
        packed |= np.int32(st16[j]) << (2 * j)
    p = pos[2 * packed + ((n + 1) & 1)]
    if p < 0:
        return -1
    up = st16[12:16].copy()
    t = 0
    nesc = epos.shape[0]
    while True:
        if p == 0 and up[0] == 2 and up[1] == 2 and up[2] == 2 and up[3] == 2:
            return t
        e = np.searchsorted(epos, p)
        while e < nesc:
            c = ecode[e]
            j = 0
            while c != 3 and j < 4:
                s = up[j]
                up[j] = NS[s, c]
                c = OUT[s, c]
                j += 1
            e += 1
        t += P - p
        p = 0
        if t > 2 * (1 << 32):
            return -2


def bits_low(B, gpu):
    return (B + 1) + bits(gpu)


class Runner:
    """Drives the engine and the stream hybrid; keeps the checkpoint of the current period."""

    def __init__(self, S0, proto, base, log=print, tag=''):
        self.S0, self.proto, self.base, self.log = S0, proto, base, log
        self.tag = tag                     # prefix of the engine's file names (parallel runs)
        self.bits_low0 = S0 + 1            # anchor: stage 0 = 3, stages 1..S0-1 fresh
        self.top = TOP_B

    def ck(self, B, gpu, n, V_low, hyb, period=0):
        return dict(B=B, gpu=list(gpu), n=n, V_low=V_low, hyb=hyb.snapshot(), period=period)

    def run_level(self, ckpt, periods, stop_aligned=False, tag=None, on_period=None):
        """Run up to `periods` periods at ckpt['B'] from ckpt. Returns (status, ckpt at the start of
        the period where it happened, or the final ckpt)."""
        B = ckpt['B']
        hyb = StreamHybrid.restore(ckpt['hyb'], self.proto, self.base)
        n, V_low, gpu = ckpt['n'], ckpt['V_low'], list(ckpt['gpu'])
        done = 0
        t0 = time.time()
        extra = ('--find-class',) if table_level(B) and ckpt.get('find_class') else ()
        period = ckpt.get('period', 0) if table_level(B) else 0     # table class (only levels with tables use it)
        up = (level_above(B, self.top) - B) if B < self.top else 4    # stages to the next level up
        for p, codes, dv, st in engine_records(B, gpu, periods, period, tag or '%sB%d' % (self.tag, B), extra):
            start = self.ck(B, gpu, n, V_low, hyb, p)
            r = hyb.process(codes, (B, n))
            if r != 'OK':
                self.log('  B=%d: %s in period starting at bounce %d (signal %d of %d), cut %d' % (
                    B, r, n, hyb.info['index'], len(codes), hyb.info.get('cut', -1)))
                return r, start, hyb
            n += 4 ** B
            V_low += closed_entries(B) + dv
            gpu = st
            period = p + 1
            done += 1
            if on_period is not None:
                on_period(self.ck(B, gpu, n, V_low, hyb, period), hyb)
            if stop_aligned and all(s == 2 for s in gpu[:up]):
                return 'ALIGNED', self.ck(B, gpu, n, V_low, hyb, period), hyb
        return 'DONE', self.ck(B, gpu, n, V_low, hyb, period), hyb

    def window(self, ckpt, limit=None):
        """Finish from a W(16) boundary at bounce level with FastHybrid. Returns the FastHybrid."""
        assert ckpt['B'] == 16
        hyb = StreamHybrid.restore(ckpt['hyb'], self.proto, self.base)
        full = [3] + [2] * 15 + list(ckpt['gpu']) + list(hyb.st)
        assert len(full) == hyb.C
        clock = hyb.clock(ckpt['n'], ckpt['V_low'], bits_low(16, ckpt['gpu']))
        fh = FastHybrid(hyb.C, [0], self.proto, self.base, start_states=full, cap=len(hyb.tape), cmax=hyb.cmax)
        fh.tape = hyb.tape.copy()
        fh.n, fh.clock = ckpt['n'], clock
        fh.min_cut = min(hyb.min_cut, hyb.C)
        r = fh.run(ckpt['n'] + (limit if limit is not None else 4 ** 16))
        return r, fh

    def climb(self, fh, S0, cmax):
        """From a bounce-level FastHybrid that has passed a deep disturbance, continue at bounce
        level until the cut is back at S0 + 2 or above and stages 0..15 are at the anchor state,
        then return a W(16) checkpoint. Returns ('HALT', fh) if it halts on the way, ('BOTTOM', fh)
        if the disturbance reaches the bottom of the counter (wall reset territory)."""
        cyc = low_cycle(12)
        while True:
            if fh.C < S0 + 2:
                r = fh.run(fh.n + (1 << 24))
                if r in ('HALT', 'MACRO'):
                    return ('HALT' if r == 'HALT' else 'BOTTOM'), fh
                continue
            t = int(align16(np.array(fh.st[:16], dtype=np.int8), fh.n % 2, *cyc, NS, OUT))   # parity only (n > 2^63)
            if t < 0:
                raise RuntimeError('stages 0..15 are not on the counter cycle')
            if t == 0:
                break
            r = fh.run(fh.n + t)
            if r in ('HALT', 'MACRO'):
                return ('HALT' if r == 'HALT' else 'BOTTOM'), fh
        hyb = StreamHybrid(S0, fh.C, fh.st[S0:], fh.tape, self.proto, self.base, cmax)
        hyb.n0, hyb.clock0, hyb.bits_ref = fh.n, fh.clock, bits(fh.st[:S0])
        hyb.min_cut = fh.min_cut
        self.log('  climb: back on the GPU at bounce %d, cut %d' % (fh.n, fh.C))
        return 'OK', dict(B=16, gpu=list(fh.st[16:S0]), n=fh.n, V_low=0, hyb=hyb.snapshot())

    def drive(self, ckpt, top, top_periods, on_period=None):
        """Run to the outcome: GPU at base depth `top` (24 in production), descending to locate a
        halt or a deep disturbance, and climbing back afterwards. Returns ('HALT', FastHybrid),
        ('BOTTOM', FastHybrid) if a disturbance reaches the bottom of the counter, or ('DONE', ckpt)
        after top_periods periods at the top level (counted per call of run_level)."""
        self.top = top
        while True:
            B = ckpt['B']
            if B >= top:
                r, ck, h = self.run_level(ckpt, top_periods, on_period=on_period)
                if r == 'DONE':
                    return 'DONE', ck
            else:
                B3 = level_above(B, top)
                if all(s == 2 for s in ckpt['gpu'][:B3 - B]):
                    ckpt = dict(ckpt, B=B3, gpu=list(ckpt['gpu'][B3 - B:]), find_class=table_level(B3))
                    self.log('  climb: aligned, up to B=%d at bounce %d' % (B3, ckpt['n']))
                    continue
                r, ck, h = self.run_level(ckpt, 4 ** (B3 - B) + 44, stop_aligned=True, on_period=on_period)
                if r == 'ALIGNED':
                    ckpt = ck
                    continue
                if r == 'DONE':
                    raise RuntimeError('no alignment within %d periods at B=%d' % (4 ** (B3 - B) + 44, B))
            res, fh = self.locate(r, ck)
            if res == 'HALT':
                return 'HALT', fh
            if res == 'MACRO':
                return 'BOTTOM', fh
            r2, ckpt = self.climb(fh, self.S0, h.cmax)
            if r2 in ('HALT', 'BOTTOM'):
                return r2, ckpt

    def locate(self, status, ckpt):
        """Descend from a period of W(B) where `status` (HALT or DEEP) happened, to bounce level."""
        while ckpt['B'] > 16:
            B2 = level_below(ckpt['B'])
            # one period of W(B) is 4^(B-B2) periods of W(B2), so the table class scales with it
            sub = dict(ckpt, B=B2, gpu=[2] * (ckpt['B'] - B2) + list(ckpt['gpu']),
                       period=ckpt.get('period', 0) * 4 ** (ckpt['B'] - B2), find_class=False)
            r, c2, _ = self.run_level(sub, 4 ** (ckpt['B'] - B2))
            if r not in ('HALT', 'DEEP'):
                raise RuntimeError('descent to B=%d found no %s within the period' % (B2, status))
            ckpt = c2
        return self.window(ckpt)

