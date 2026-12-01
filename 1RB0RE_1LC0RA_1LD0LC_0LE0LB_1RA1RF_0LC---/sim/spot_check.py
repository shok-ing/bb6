"""Check chosen periods of the run with the proved checker.

For a record k, the GPU re-runs the stretch to record k+1 with its full output: every signal that
enters pair 72, the visit count and the end states of the lowest 72 pairs (the records do not keep
these). The checker extracted from Rocq then starts from record k's configuration, takes that output
as the claim for the lowest 72 pairs (the only thing it trusts), does everything above them itself,
and must arrive at record k+1's configuration after exactly record k+1's steps minus record k's.
The two programs may put the cut in different places, so configurations are compared as the wall,
the lowest 72 pairs, and the cells from pair 72 on.

    python3 sim/spot_check.py records K [K ...]      K: a record number, rand:N for N random ones
                                                     (drawn with --seed S), or halt for the period
                                                     that ends in the halt
The checker is rocq/checker/checker (bash rocq/build.sh); set CHECKER to run it another way, e.g.
CHECKER="wsl -e /path/to/checker" on Windows.
"""
import argparse, os, random, shlex, subprocess, sys, tempfile, time
import numpy as np
import numba as nb
from proof_log import ProofLog, record_ckpt, tape_dec
from stream_hybrid import engine_records, closed_entries, GPU

HERE = os.path.dirname(os.path.abspath(__file__))
S0 = 72
B = 24                              # the base word of the GPU periods (--base: 24, 23 or 22)
CM, LF, TGT = 64, 10 ** 9, 140 - S0    # checker limits: cut moves per signal, cell steps per crossing, pairs to keep above S0
A, Bb = '010', '011'


def cells_from_s0(up, tape_bits):
    """The tape from pair S0 on: pairs `up` in their rest form, then the literal cells, trailing 0s dropped."""
    s = ''.join((A if q >> 1 else Bb) + (A if q & 1 else Bb) for q in up) + tape_bits
    return s.rstrip('0')


def config(rec):
    """(odd, k, low, cells) of a state record: the wall b^w with w = 3 + n (k pairs bb, one more b if
    w is odd), the lowest 72 pairs (the base pairs at their anchor states at a period boundary), and
    the cells from pair 72 on."""
    ck = record_ckpt(rec)
    w = 3 + ck['n']
    low = [3] + [2] * (ck['B'] - 1) + list(ck['gpu'])
    t = tape_dec(rec['hyb']['tape'])
    lit = ''.join(map(str, t[12:].tolist()))
    return w % 2, w // 2, low, cells_from_s0(ck['hyb']['st'], lit), ck


def wsl_path(p):
    p = os.path.abspath(p)
    return '/mnt/' + p[0].lower() + p[2:].replace('\\', '/')


def check(plog, k, checker, tag):
    rec, nxt = plog.record(k), plog.record(k + 1)
    if nxt['kind'] != 'state':
        return False, 'record %d is the outcome: use the halting-period check' % (k + 1)
    odd, kw, low, cells, ck = config(rec)
    periods = (nxt['n'] - rec['n']) // 4 ** B
    assert periods * 4 ** B == nxt['n'] - rec['n']
    d = ck['B'] - B                   # the same boundary seen from W(B): pairs B.. at rest, class x 4^d
    gpu, period = [2] * d + list(ck['gpu']), ck['period'] * 4 ** d
    t0 = time.time()
    work = tempfile.mkdtemp(prefix='spot_')
    rp, sp = os.path.join(work, 'records.txt'), os.path.join(work, 'state.txt')
    acts = 0
    with open(rp, 'w') as f:
        for p, codes, dv, st in engine_records(B, gpu, periods, period, tag):
            low_after = [3] + [2] * (B - 1) + list(st)
            code = (np.asarray(codes, dtype=np.uint8) + 48).tobytes().decode() if len(codes) else '-'
            f.write('%d %d %s %s\n' % (4 ** B, closed_entries(B) + dv, ''.join(map(str, low_after)), code))
    t_gpu = time.time() - t0
    with open(sp, 'w') as f:
        f.write('odd %d\nk %d\nlow %s\nup %s\nL %s\n' % (odd, kw, ''.join(map(str, low)),
                ''.join(map(str, ck['hyb']['st'])), ''.join(map(str, tape_dec(rec['hyb']['tape'])[12:].tolist())).rstrip('0')))
    cmd = shlex.split(checker)
    conv = wsl_path if cmd[0] == 'wsl' else os.path.abspath
    out = subprocess.run(cmd + ['state:' + conv(sp), str(S0), str(CM), str(LF), str(TGT), conv(rp)],
                         capture_output=True, text=True)
    t_chk = time.time() - t0 - t_gpu
    end = dict(l.split(' ', 2)[1:] for l in out.stdout.splitlines() if l.startswith('end '))
    if not end:
        return False, 'checker gave no end state: %s %s' % (out.stdout[-300:], out.stderr[-300:])
    odd2, kw2, low2, cells2, _ = config(nxt)
    up = [int(c) for c in end['up']]
    got = dict(odd=int(end['odd']), k=int(end['k']), low=[int(c) for c in end['low']],
               cells=cells_from_s0(up, end['L']), steps=int(end['acc']))
    want = dict(odd=odd2, k=kw2, low=low2, cells=cells2, steps=nxt['steps'] - rec['steps'])
    bad = [x for x in want if got[x] != want[x]]
    for f in (rp, sp):
        os.remove(f)
    os.rmdir(work)
    info = '%d period(s) of 4^%d, cut %d -> %d (log %d -> %d), activations in the log %d, %.0f s GPU, %.0f s checker' % (
        periods, B, S0 + len(ck['hyb']['st']), S0 + len(up), rec['hyb']['C'], nxt['hyb']['C'],
        nxt['hyb']['activations'] - rec['hyb']['activations'], t_gpu, t_chk)
    if bad:
        return False, 'DIFFERENT in %s; %s' % (', '.join(bad), info)
    return True, 'SAME (wall, lowest 72 pairs, %d cells from pair 72, %d steps); %s' % (
        len(cells2), want['steps'], info)


@nb.njit(cache=True)
def low_bounces(st, odd, nbounces, NS, OUT):
    """The lowest pairs `st` (in place) through `nbounces` bounces, the first with input O0 if odd
    else E: the pair rule applied bounce by bounce. Returns the signals leaving the last pair and the
    number of pair visits."""
    out = np.empty(1 << 16, np.int8)
    m, vis = 0, 0
    for i in range(nbounces):
        c = 0 if odd else 2
        j = 0
        while c != 3 and j < st.shape[0]:
            s = st[j]
            st[j] = NS[s, c]
            c = OUT[s, c]
            j += 1
        vis += j
        if c != 3:
            out[m] = c
            m += 1
        odd = not odd
    return out[:m], vis


def check_halt(plog, checker, tag):
    """The halting period: from the last state record, the GPU runs whole periods of 4^B, then 4^20
    and 4^16 bounces up to the one containing the halt, the CPU the pair rule for the bounces left
    before the halting bounce (in records of 65,536), and the checker the halting bounce itself."""
    from contact_fast import NS, OUT
    rec, out = plog.record(plog.count - 2), plog.record(plog.count - 1)
    assert out['kind'] == 'outcome' and out['status'] == 'HALT'
    odd0, kw, low, cells, ck = config(rec)
    left = out['n'] - rec['n']            # whole bounces before the halting one
    d = ck['B'] - B
    gpu, period, n = [2] * d + list(ck['gpu']), ck['period'] * 4 ** d, rec['n']
    t0 = time.time()
    work = tempfile.mkdtemp(prefix='spot_')
    rp, sp = os.path.join(work, 'records.txt'), os.path.join(work, 'state.txt')
    plan = []
    with open(rp, 'w') as f:
        levels = [B, 20, 16]
        for li, lev in enumerate(levels):
            m = left // 4 ** lev
            plan.append('%d x 4^%d' % (m, lev))
            if m:
                for p, codes, dv, st in engine_records(lev, gpu, m, period if lev == B else 0, tag):
                    code = (np.asarray(codes, dtype=np.uint8) + 48).tobytes().decode() if len(codes) else '-'
                    f.write('%d %d %s %s\n' % (4 ** lev, closed_entries(lev) + dv,
                                               ''.join(map(str, [3] + [2] * (lev - 1) + list(st))), code))
                    gpu = list(st)
            left -= m * 4 ** lev
            n += m * 4 ** lev
            nxt_lev = levels[li + 1] if li + 1 < len(levels) else 12
            gpu = [2] * (lev - nxt_lev) + gpu     # the next level down: those pairs at rest at this boundary
        st = np.array([3] + [2] * 11 + gpu, dtype=np.int8)
        assert len(st) == S0
        plan.append('%d bounces on the CPU, then the halting bounce' % left)
        odd = (3 + n) % 2 == 1
        while left >= 0:
            nz = min(left, 1 << 16) if left else 1          # the last record is the halting bounce alone
            w, vis = low_bounces(st, odd, nz, NS, OUT)
            f.write('%d %d %s %s\n' % (nz, vis, ''.join(map(str, st.tolist())),
                                       ''.join(map(str, w.tolist())) if len(w) else '-'))
            odd = odd if nz % 2 == 0 else not odd
            left -= nz
            if nz == 1 and left < 0:
                break
    t_rec = time.time() - t0
    with open(sp, 'w') as f:
        f.write('odd %d\nk %d\nlow %s\nup %s\nL %s\n' % (odd0, kw, ''.join(map(str, low)),
                ''.join(map(str, ck['hyb']['st'])), ''.join(map(str, tape_dec(rec['hyb']['tape'])[12:].tolist())).rstrip('0')))
    cmd = shlex.split(checker)
    conv = wsl_path if cmd[0] == 'wsl' else os.path.abspath
    res = subprocess.run(cmd + ['state:' + conv(sp), str(S0), str(CM), str(LF), str(TGT), conv(rp)],
                         capture_output=True, text=True)
    t_chk = time.time() - t0 - t_rec
    for f in (rp, sp):
        os.remove(f)
    os.rmdir(work)
    lines = res.stdout.splitlines()
    halt = [l for l in lines if l.startswith('halt:')]
    whole = [l for l in lines if l.startswith('whole run')]
    if not halt:
        return False, 'the checker found no halt: %s %s' % (res.stdout[-400:], res.stderr[-300:])
    x = int(halt[0].split()[1])
    y = int(whole[0].split('exactly ')[1].split()[0]) if whole else None
    want = out['halt_steps'] - rec['steps']
    info = '%s; %.0f s records, %.0f s checker' % (', '.join(plan), t_rec, t_chk)
    if x != want or y != want:
        return False, 'DIFFERENT: checker %s / %s steps after the record, the run %d; %s' % (x, y, want, info)
    return True, ('SAME: the checker halts %d steps after record %d, so after exactly %d steps from the '
                  'blank tape (busy beaver count %d); %s' % (x, plog.count - 2, out['halt_steps'],
                                                              out['halt_steps'] + 1, info))


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('logdir')
    ap.add_argument('records', nargs='+')
    ap.add_argument('--seed', type=int, default=None)
    ap.add_argument('--base', type=int, choices=(24, 23, 22), default=24,
                    help='base word of the GPU periods: 24 (32 GB cards), 23 (16 GB), 22 (8 GB)')
    a = ap.parse_args(argv)
    global B
    B = a.base
    plog = ProofLog(a.logdir, readonly=True)
    last = plog.count - 2                    # the last state record with a state record after it
    rng = random.Random(a.seed)
    ks = []
    for r in a.records:
        if r == 'halt':
            ks.append('halt')
        elif r.startswith('rand:'):
            ks += sorted(rng.randrange(0, last) for _ in range(int(r[5:])))
        else:
            ks.append(int(r))
    checker = os.environ.get('CHECKER') or os.path.join(os.path.dirname(HERE), 'rocq', 'checker', 'checker')
    tag = 'spot%d_' % os.getpid()
    bad = 0
    try:
        for k in ks:
            if k == 'halt':
                ok, msg = check_halt(plog, checker, tag)
                print('record %d -> halt: %s' % (plog.count - 2, msg), flush=True)
            else:
                ok, msg = check(plog, k, checker, tag)
                print('record %d -> %d: %s' % (k, k + 1, msg), flush=True)
            bad += not ok
    finally:
        for f in os.listdir(GPU):
            if f.startswith('sh_' + tag):
                os.remove(os.path.join(GPU, f))
    print('%d checked, %s' % (len(ks), 'all SAME' if not bad else '%d DIFFERENT' % bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
