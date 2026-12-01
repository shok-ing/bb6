"""Re-execute stretches of the production run from its proof log and compare with the log.

Usage:
  python check_log.py LOGDIR [--from I] [--to J] [--mode same|w20] [--sample K] [--len M] [--seed S]
                             [--root COUNT:HEX]

The log is checked first: the Merkle root of the first COUNT leaf hashes must equal the published
root (the last line of LOGDIR/roots.txt, or --root), and every record read must match its leaf
hash. Then each segment [i, j] starts from record i alone, runs the driver forward, and compares the
state at every following period boundary byte for byte with records i+1..j (and with the outcome
record, if j is the outcome).

  --mode same   rerun with the production setup (the record's own top level: W(24) on one GPU with
                engine5; W(25) needs the split base on several GPUs, BB6_TOP=25 and engine7);
                every kind of transition: plain periods, descents and climbs, the outcome
  --mode w24    for the W(25) records (560,000 on): run each period of W(25) as 4 periods of W(24)
                on one GPU, a different base word and engine from the run's, and compare at every
                W(25) boundary; the end of the log is located from W(24) down, and the outcome
                record must come out the same
  --mode w20    rerun each plain 24-stage period as 256 periods of the 20-stage word, which has no
                tables: a different GPU computation of the same bounces. Other transitions are
                skipped (and counted) in this mode
  --sample K    instead of one segment, K random segments of M transitions each (--len, default 1)

Segments are independent, so a full check can be split over processes or machines with --from/--to.
Each segment pays the engine's start-up once, so long segments are cheaper per transition. The
24-stage word does not fit in VRAM twice: run mode same while the production run is stopped, or on
another GPU.
"""
import argparse, gc, glob, os, random, sys, time
from collections import Counter
from proof_log import ProofLog, encode, decode, state_record, outcome_record, record_ckpt, mth
from stream_hybrid import Runner, GPU, load_protocol

HERE = os.path.dirname(os.path.abspath(__file__))


class Stop(Exception):
    pass


class Mismatch(Exception):
    pass


def _short(x):
    s = repr(x)
    return s if len(s) < 80 else s[:77] + '...'


def diff(a, b):
    """Where two encoded records differ (rerun first, log second)."""
    out = []

    def walk(x, y, path):
        if len(out) >= 6:
            return
        if isinstance(x, dict) and isinstance(y, dict):
            for k in sorted(set(x) | set(y)):
                if k not in x or k not in y:
                    out.append('%s.%s only in the %s' % (path, k, 'log' if k in y else 'rerun'))
                else:
                    walk(x[k], y[k], path + '.' + k)
        elif isinstance(x, list) and isinstance(y, list) and len(x) == len(y):
            for i, (u, v) in enumerate(zip(x, y)):
                walk(u, v, '%s[%d]' % (path, i))
        elif x != y:
            out.append('%s: rerun %s, log %s' % (path, _short(x), _short(y)))

    walk(decode(a), decode(b), 'record')
    return '; '.join(out) or 'byte difference only'


def kind(a, b):
    if b['kind'] == 'outcome':
        return 'to the outcome (%s)' % b['status']
    if a['B'] == b['B'] and b['n'] - a['n'] == 4 ** a['B']:
        return 'period of W(%d)' % a['B']
    if b['B'] > a['B']:
        return 'climb W(%d) -> W(%d)' % (a['B'], b['B'])
    return 'descent W(%d) -> W(%d), bounce level, climb' % (a['B'], b['B'])


def check_same(plog, run, i, j):
    """Rerun records i..j with the production driver. Returns (ok, message, Counter of transitions)."""
    rec_i = plog.record(i)
    if rec_i['kind'] != 'state':
        raise ValueError('record %d is the outcome; a segment starts at a state record' % i)
    top = rec_i['top']
    kinds = Counter()
    st = dict(expect=i + 1, prev=rec_i)

    def on_period(c, h):
        k = st['expect']
        got = encode(state_record(k, c, top))
        want = plog.raw(k)
        if got != want:
            raise Mismatch('record %d (%s): %s' % (k, kind(st['prev'], decode(want)), diff(got, want)))
        r = decode(want)
        kinds[kind(st['prev'], r)] += 1
        st['expect'], st['prev'] = k + 1, r
        if k >= j:
            raise Stop

    try:
        try:
            r, x = run.drive(record_ckpt(rec_i), top, max(1, j - i), on_period=on_period)
        except Stop:
            return True, 'OK', kinds
        except Mismatch as e:
            return False, 'MISMATCH at %s' % e, kinds
    finally:
        gc.collect()                       # closes the engine stream (kills the engine process)
    k = st['expect']
    if r == 'DONE':
        return False, 'rerun stopped at record %d before reaching %d' % (k - 1, j), kinds
    want = plog.raw(k)
    w = decode(want)
    if w['kind'] != 'outcome':
        return False, 'MISMATCH at record %d: the rerun ended in %s at bounce %d, the log continues' % (
            k, r, 348 + x.n), kinds
    got = encode(outcome_record(k, r, x))
    if got != want:
        return False, 'MISMATCH at record %d (outcome): %s' % (k, diff(got, want)), kinds
    kinds[kind(st['prev'], w)] += 1
    if k != j:
        return False, 'the log has records after its outcome (%d)' % k, kinds
    return True, 'OK', kinds


def check_w24(plog, run, i, j):
    """Rerun records i..j, all at period boundaries of W(25) (record 560,000 on: its last W(24)
    record is W(25)-aligned), as periods of W(24) on one GPU. Returns like check_same."""
    rec_i = plog.record(i)
    if rec_i['kind'] != 'state' or rec_i['B'] not in (24, 25):
        raise ValueError('record %d is not a state record at W(24) or W(25)' % i)
    ck = record_ckpt(rec_i)
    if ck['B'] == 25:                      # the same boundary seen from W(24): stage 24 at rest, class x4
        p25 = ck['period']
        ck = dict(ck, B=24, gpu=[2] + list(ck['gpu']), period=4 * ck['period'], find_class=False)
    else:                                  # record 560,000: the run climbed to W(25) here, and the engine's
        nxt = plog.record(i + 1)           # class search chose the W(25) period labels: take them from the log
        p25 = nxt['period'] - 1 if nxt.get('B') == 25 else ck['period'] // 4
    n0, p24 = ck['n'], ck['period']
    kinds = Counter()
    st = dict(expect=i + 1, prev=rec_i)

    def on_period(c, h):
        if c['B'] != 24 or (c['n'] - n0) % 4 ** 25:
            return                         # inside a period of W(25)
        k = st['expect']
        if c['gpu'][0] != 2:
            raise Mismatch('record %d: stage 24 is %d at a W(25) boundary' % (k, c['gpu'][0]))
        c25 = dict(c, B=25, gpu=list(c['gpu'][1:]), period=p25 + (c['period'] - p24) // 4)
        got, want = encode(state_record(k, c25, 25)), plog.raw(k)
        if got != want:
            raise Mismatch('record %d (period of W(25) as 4 of W(24)): %s' % (k, diff(got, want)))
        kinds['period of W(25) as 4 of W(24)'] += 1
        st['expect'], st['prev'] = k + 1, decode(want)
        if k >= j:
            raise Stop

    try:
        try:
            r, x = run.drive(ck, 24, 4 * max(1, j - i), on_period=on_period)
        except Stop:
            return True, 'OK', kinds
        except Mismatch as e:
            return False, 'MISMATCH at %s' % e, kinds
    finally:
        gc.collect()
    k = st['expect']
    if r == 'DONE':
        return False, 'rerun stopped at record %d before reaching %d' % (k - 1, j), kinds
    want = plog.raw(k)
    if decode(want)['kind'] != 'outcome':
        return False, 'MISMATCH at record %d: the rerun ended in %s at bounce %d, the log continues' % (
            k, r, 348 + x.n), kinds
    got = encode(outcome_record(k, r, x))
    if got != want:
        return False, 'MISMATCH at record %d (outcome): %s' % (k, diff(got, want)), kinds
    kinds['to the outcome (%s), located from W(24)' % r] += 1
    return True, 'OK', kinds


def plain(a, b):
    return (a['kind'] == b['kind'] == 'state' and a['B'] == b['B'] == 24 and b['n'] - a['n'] == 4 ** 24)


def check_w20(plog, run, i, j):
    """Rerun the plain W(24) periods among records i..j as 256 periods of W(20) each."""
    kinds = Counter()
    k = i
    while k < j:
        rk = plog.record(k)
        m, last = k, rk
        while m < j:
            nxt = plog.record(m + 1)
            if not plain(last, nxt):
                break
            m, last = m + 1, nxt
        if m == k:
            kinds['skipped (%s)' % kind(rk, plog.record(k + 1))] += 1
            k += 1
            continue
        ck = record_ckpt(rk)
        sub = dict(ck, B=20, gpu=[2, 2, 2, 2] + list(ck['gpu']))
        st = dict(count=0, expect=k + 1)

        def cb(c, h):
            st['count'] += 1
            if st['count'] % 256:
                return
            e = st['expect']
            if c['gpu'][:4] != [2, 2, 2, 2]:
                raise Mismatch('record %d: stages 20..23 are %s after 256 periods of W(20)' % (e, c['gpu'][:4]))
            c24 = dict(B=24, gpu=c['gpu'][4:], n=c['n'], V_low=c['V_low'], hyb=c['hyb'],
                       period=rk['period'] + st['count'] // 256)
            got, want = encode(state_record(e, c24, rk['top'])), plog.raw(e)
            if got != want:
                raise Mismatch('record %d (period of W(24) as W(20)): %s' % (e, diff(got, want)))
            kinds['period of W(24) as 256 of W(20)'] += 1
            st['expect'] = e + 1

        try:
            r, _, _ = run.run_level(sub, 256 * (m - k), on_period=cb)
        except Mismatch as e:
            return False, 'MISMATCH at %s' % e, kinds
        finally:
            gc.collect()
        if r != 'DONE' or st['expect'] != m + 1:
            return False, 'MISMATCH: W(20) rerun from record %d ended in %s at record %d' % (
                k, r, st['expect'] - 1), kinds
        k = m
    return True, 'OK', kinds


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('logdir')
    ap.add_argument('--from', dest='i', type=int, default=0)
    ap.add_argument('--to', dest='j', type=int, default=None)
    ap.add_argument('--mode', choices=('same', 'w24', 'w20'), default='same')
    ap.add_argument('--sample', type=int, default=0)
    ap.add_argument('--len', type=int, default=1)
    ap.add_argument('--seed', type=int, default=None)
    ap.add_argument('--root', default=None, help='COUNT:HEX, instead of the last line of roots.txt')
    a = ap.parse_args(argv)

    plog = ProofLog(a.logdir, readonly=True)
    if a.root:
        c, h = a.root.split(':')
        pub = (int(c), bytes.fromhex(h))
    else:
        pub = plog.published()
        if pub is None:
            raise SystemExit('no published root: give --root COUNT:HEX')
    N, root = pub
    if N > plog.count:
        raise SystemExit('the root covers %d records, the log has %d' % (N, plog.count))
    if mth(plog.leaves()[:N]) != root:
        print('Merkle root of the first %d records does NOT match %s' % (N, root.hex()))
        return 1
    print('log: %d records committed by root %s (matches)' % (N, root.hex()))

    j_max = N - 1
    if a.sample:
        rng = random.Random(a.seed)
        segs = []
        for _ in range(a.sample):
            s = rng.randrange(0, max(1, j_max - a.len + 1))
            segs.append((s, min(j_max, s + a.len)))
        segs.sort()
    else:
        segs = [(a.i, j_max if a.j is None else min(a.j, j_max))]

    proto, base = load_protocol()
    tag = 'chk%d_' % os.getpid()
    S0 = plog.record(0)['hyb']['S0']
    run = Runner(S0, proto, base, log=lambda m: print('   ', m.strip(), flush=True), tag=tag)
    bad, total = 0, Counter()
    t_all = time.time()
    try:
        for i, j in segs:
            if j <= i:
                continue
            while plog.record(i)['kind'] != 'state':
                i -= 1
            t0 = time.time()
            try:
                ok, msg, kinds = dict(same=check_same, w24=check_w24, w20=check_w20)[a.mode](plog, run, i, j)
            except RuntimeError as e:          # a record that does not match its leaf hash, an engine error
                ok, msg, kinds = False, 'FAILED: %s' % e, Counter()
            total.update(kinds)
            bad += not ok
            print('records %d..%d [%s]: %s  (%s)  %.1fs' % (i, j, a.mode, msg,
                  ', '.join('%d %s' % (v, k) for k, v in sorted(kinds.items())) or 'nothing checked',
                  time.time() - t0), flush=True)
    finally:
        for f in glob.glob(os.path.join(GPU, 'sh_%s*' % tag)):
            try:
                os.remove(f)
            except OSError:
                pass
    print('%d segment(s), %s; transitions: %s  [%.0fs]' % (
        len(segs), 'all OK' if not bad else '%d FAILED' % bad,
        ', '.join('%d %s' % (v, k) for k, v in sorted(total.items())), time.time() - t_all))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
