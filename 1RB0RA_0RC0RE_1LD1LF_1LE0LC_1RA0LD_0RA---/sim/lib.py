"""Shared pieces for this machine's scripts: the code, engines, records and checker of the related
machine 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- (by relative path, REL), the checker runner, and
configuration helpers. Configurations are compared as the wall, the lowest 72 pairs and the cells from
pair 72 on, since two programs may put the cut in different places."""
import os, sys, subprocess, shlex
HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(HERE)
REL = os.path.join(os.path.dirname(TOP), '1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---')
RUN = os.path.join(TOP, 'run')
WORK = os.environ.get('PARTNER_WORK') or os.path.join(TOP, 'work')
RECORDS = os.environ.get('BB6_RECORDS') or os.path.join(REL, 'records')     # 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---'s proof log
os.makedirs(WORK, exist_ok=True)
sys.path.insert(0, os.path.join(REL, 'sim'))
import numpy as np
from proof_log import ProofLog, record_ckpt, tape_dec
from stream_hybrid import engine_records, closed_entries
from spot_check import cells_from_s0, wsl_path

S0, CM, LF, TGT = 72, 64, 10 ** 9, 140 - 72
_ck = os.environ.get('CHECKER')
CHECKER = shlex.split(_ck) if _ck else (['wsl', '-e', wsl_path(os.path.join(REL, 'rocq', 'checker', 'checker'))]
                                        if os.name == 'nt' else [os.path.join(REL, 'rocq', 'checker', 'checker')])
conv = wsl_path if CHECKER[0] == 'wsl' else os.path.abspath


def code_str(codes):
    return (np.asarray(codes, dtype=np.uint8) + 48).tobytes().decode() if len(codes) else ''


def gpu_records(paths, B, gpu, counts, period, tag, first=False):
    """The engine at W(B) from pairs B..71 `gpu` for sum(counts) periods in one go, counts[i] records to
    paths[i] (nz V low code, as the checker reads them). first: the first record starts at the anchor
    (bounce 348) and becomes the claim from bounce 349 (Rocq's first_rec). Returns the pairs after."""
    it = engine_records(B, gpu, sum(counts), period, tag)
    st, done = list(gpu), 0
    for path, cnt in zip(paths, counts):
        with open(path, 'w') as f:
            for _ in range(cnt):
                p, codes, dv, st = next(it)
                nz, V, code = 4 ** B, closed_entries(B) + dv, code_str(codes)
                if first and done == 0:
                    nz, V, code = nz - 1, V - S0, code[1:]
                f.write('%d %d %s %s\n' % (nz, V, ''.join(map(str, [3] + [2] * (B - 1) + list(st))), code or '-'))
                done += 1
    for _ in it:
        pass
    return st


def run_checker(state, recpath, work=WORK):
    """The checker from `state` (odd, k, low, up, L) over a records file. Returns the end state (with acc,
    the steps), or {'stop': ..., 'code', 'record', 'state'} if it stopped inside a long record (the
    partner halts or gets stuck there), or {'stop': ..., 'halt': steps} if it halted in a short one."""
    sp = os.path.join(work, 'state.txt')
    with open(sp, 'w') as f:
        f.write('odd %d\nk %d\nlow %s\nup %s\nL %s\n' % (state['odd'], state['k'], ''.join(map(str, state['low'])),
                                                        ''.join(map(str, state['up'])), state['L']))
    r = subprocess.run(CHECKER + ['state:' + conv(sp), str(S0), str(CM), str(LF), str(TGT), conv(recpath)],
                       capture_output=True, text=True)
    out = r.stdout.splitlines()
    def block(tag):
        d = dict(l.split(' ', 2)[1:] for l in out if l.startswith(tag + ' '))
        return dict(odd=int(d['odd']), k=int(d['k']), low=[int(c) for c in d['low']], up=[int(c) for c in d['up']],
                    L=d['L'], acc=int(d['acc'])) if d else None
    stop = [l for l in out if l.startswith('stopped in record')]
    if stop:
        return dict(stop=True, record=int(stop[0].split()[3]), code=int(stop[0].split('code ')[1].rstrip(')')),
                    state=block('stop'))
    halt = [l for l in out if l.startswith('halt:')]
    if halt:
        return dict(stop=True, record=-1, code=3, state=None, halt=int(halt[0].split()[1]))
    end = block('end')
    if end is None:
        raise RuntimeError('checker: %s %s' % (r.stdout[-400:], r.stderr[-400:]))
    return end


def record_state(rec):
    """Checker configuration of one of 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---'s records."""
    ck = record_ckpt(rec)
    w = 3 + ck['n']
    L = ''.join(map(str, tape_dec(rec['hyb']['tape'])[12:].tolist())).rstrip('0')
    return dict(odd=w % 2, k=w // 2, low=[3] + [2] * (ck['B'] - 1) + list(ck['gpu']), up=list(ck['hyb']['st']), L=L)


def cells(state):
    return cells_from_s0(state['up'], state['L'])


def split_cells(c, cut_max=140):
    """Cells from pair 72 on as (up, L): rest pairs up to pair cut_max - 1, then cells."""
    up, i = [], 0
    while 72 + len(up) < cut_max and c[i:i + 6] in ('011011', '011010', '010011', '010010'):
        up.append({'011011': 0, '011010': 1, '010011': 2, '010010': 3}[c[i:i + 6]])
        i += 6
    return up, c[i:].rstrip('0')


def one_insert(short, long_):
    """(position, block) if long_ is short with one block inserted, else None."""
    if len(long_) <= len(short):
        return None
    i = 0
    while i < len(short) and long_[i] == short[i]:
        i += 1
    d = len(long_) - len(short)
    return (i, long_[i:i + d]) if long_[i + d:] == short[i:] else None
