"""This machine through the run of the related machine 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---, from
that run's record 0 to the stretch in which that machine halts.

Only the periods in which something reached that run's cut can touch the cells from two pairs below the
cut upward (run/active.txt: 1,784 of them, plus the last stretch). In between, this machine's cells there
stay as they were, and its pairs below them, its wall and its lowest 72 pairs are the related machine's.
In each such period the GPU output is the same for both machines; the proved checker runs this machine's
configuration (the related machine's pairs below, its own cells above), and its pairs below the cut must
come out equal to the related machine's again (else the counters would part and this method would stop).

    python3 sim/pass.py produce I N     GPU I of N: the GPU output of its share, into work/queue
    python3 sim/pass.py consume         the checker chain, in order (state in work/pass_state.json)
    python3 sim/pass.py rel I N         the related machine's own records through the checker (a side check)
The related machine's proof log is read from its records/ folder (or BB6_RECORDS)."""
import json, os, sys, tempfile, time
from lib import *

Q = os.path.join(WORK, 'queue')
os.makedirs(Q, exist_ok=True)
PLOG = ProofLog(RECORDS, readonly=True)


def rec(i):
    return json.loads(PLOG.raw(i).decode())


def periods_list():
    ks = [int(x) for x in open(os.path.join(RUN, 'active.txt')).read().split()]
    return sorted(set(ks + [PLOG.count - 2]))


def stretch(r, nxt):
    """(pairs 24..71 at W(24), table class, number of W(24) periods) from record r to the next."""
    ck = record_ckpt(r)
    d = ck['B'] - 24
    gpu, period = [2] * d + list(ck['gpu']), ck['period'] * 4 ** d
    n = (nxt['n'] - r['n']) // 4 ** 24 if nxt['kind'] == 'state' else 4 ** d
    return gpu, period, n


def produce(i, nw):
    tag = 'pp%d_%d_' % (i, os.getpid())
    for k in periods_list()[i::nw]:
        dst = os.path.join(Q, 'rec_%d.txt' % k)
        if not os.path.exists(dst):
            gpu, period, n = stretch(rec(k), rec(k + 1))
            gpu_records([dst + '.tmp'], 24, gpu, [n], period, tag)
            os.replace(dst + '.tmp', dst)


def wait_for(f):
    while not os.path.exists(f):
        time.sleep(2)


def consume():
    sp = os.path.join(WORK, 'pass_state.json')
    if os.path.exists(sp):
        S = json.load(open(sp))
    else:
        p0 = json.load(open(os.path.join(RUN, 'record0.json')))
        S = dict(r=0, cells=cells(p0), steps=p0['steps'], rel_steps=rec(0)['steps'], done=[], extra=0)
    work = tempfile.mkdtemp(prefix='pass_', dir=WORK)
    log = open(os.path.join(WORK, 'pass_log.jsonl'), 'a')
    for k in periods_list():
        if k < S['r'] or k in S['done']:
            continue
        r, nxt = rec(k), rec(k + 1)
        rel = record_state(r)
        cut = 6 * (r['hyb']['C'] - 2 - 72)
        up, L = split_cells(cells(rel)[:cut] + S['cells'][cut:])
        this = dict(odd=rel['odd'], k=rel['k'], low=rel['low'], up=up, L=L)
        f = os.path.join(Q, 'rec_%d.txt' % k)
        wait_for(f)
        e = run_checker(this, f, work)
        line = dict(k=k)
        S['steps'] += r['steps'] - S['rel_steps']           # quiet periods cost the same for both
        if 'stop' in e:
            S['stop'] = dict(k=k, code=e['code'], record=e['record'], state=e['state'], halt=e.get('halt'),
                             steps_at_k=S['steps'])
            json.dump(S, open(sp, 'w'))
            print('STOP in the stretch after record %d (code %d)' % (k, e['code']))
            return
        if nxt['kind'] == 'state':
            want = record_state(nxt)
            cut2 = 6 * (nxt['hyb']['C'] - 2 - 72)
            same = (e['odd'], e['k'], e['low']) == (want['odd'], want['k'], want['low']) and cells(e)[:cut2] == cells(want)[:cut2]
            line.update(same_below=same, extra=e['acc'] - (nxt['steps'] - r['steps']))
            if not same:
                S['diverged'] = dict(k=k, end=e)
                json.dump(S, open(sp, 'w'))
                print('DIVERGED below the cut in the stretch after record %d' % k)
                return
            S['steps'] += e['acc']; S['rel_steps'] = nxt['steps']; S['extra'] += line['extra']
            S['cells'], S['r'] = cells(e), k + 1
        else:                                  # the stretch in which 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- halts
            S['steps'] += e['acc']; S['rel_steps'] = None
            rl = [l.split() for l in open(f).read().splitlines()]
            S['final'] = dict(end=e, n_after=r['n'] + 4 ** 24 * stretch(r, nxt)[2], k=k, B=r['B'],
                              gpu24_after=[int(c) for c in rl[-1][2]][24:], period_after=r['period'] + 1)
            S['r'] = k + 1
            line.update(final=True)
        S['done'].append(k)
        json.dump(S, open(sp, 'w'))
        log.write(json.dumps(line) + '\n'); log.flush()
        print(json.dumps(line), flush=True)
    print('pass finished: no halt up to the end of 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---\'s run')


def check_rel(i, nw):
    work = tempfile.mkdtemp(prefix='oth_', dir=WORK)
    out = open(os.path.join(WORK, 'rel_check_%d.jsonl' % i), 'a')
    for k in periods_list()[i::nw]:
        r, nxt = rec(k), rec(k + 1)
        if nxt['kind'] != 'state':
            continue
        f = os.path.join(Q, 'rec_%d.txt' % k)
        wait_for(f)
        e, want = run_checker(record_state(r), f, work), record_state(nxt)
        ok = ('stop' not in e and (e['odd'], e['k'], e['low'], cells(e)) == (want['odd'], want['k'], want['low'], cells(want))
              and e['acc'] == nxt['steps'] - r['steps'])
        out.write(json.dumps(dict(k=k, same=ok)) + '\n'); out.flush()


if __name__ == '__main__':
    {'produce': lambda: produce(int(sys.argv[2]), int(sys.argv[3])), 'consume': consume,
     'rel': lambda: check_rel(int(sys.argv[2]), int(sys.argv[3]))}[sys.argv[1]]()
