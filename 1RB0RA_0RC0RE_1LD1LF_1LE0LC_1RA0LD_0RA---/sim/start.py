"""This machine and the related machine 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- from the blank tape
to the start of a sweep (this machine's bounce 350, the related machine's 349), exactly as Rocq's zipper
runs (TM.v, Partner.v). First, that this machine's table, mirrored and renamed A B C D E F -> C D E A B F,
is the related machine's table, so this machine is that table started in C. Then both configurations in
the checker's form (wall k = 2, pairs Q3 Q0 Q2 ... up to the cut at pair 140, then the cells), compared
with run/start349.json. Pure Python, a few seconds.

    python3 sim/start.py
"""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
X = '1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---'
Y = '1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---'


def table(s):
    t = {}
    for i, row in enumerate(s.split('_')):
        for b in (0, 1):
            tr = row[3 * b:3 * b + 3]
            t[('ABCDEF'[i], b)] = None if tr == '---' else (int(tr[0]), tr[1], tr[2])
    return t


TX, TY = table(X), table(Y)
fP = dict(A='C', B='D', C='E', D='A', E='B', F='F')
for (q, b), v in TX.items():
    w = TY[(fP[q], b)]
    assert (v is None and w is None) or (v[0], 'L' if v[1] == 'R' else 'R', fP[v[2]]) == w, (q, b)
print('%s mirrored and renamed is %s: OK' % (X, Y))


def run(q, n):
    """Rocq's zipper: n steps from mk q [] false []; (state, left cells, head, right cells), nearest first."""
    lt, rt, hd = [], [], 0
    for _ in range(n):
        w, d, q2 = TY[(q, hd)]
        if d == 'L':
            h = lt.pop() if lt else 0
            rt.append(w)
        else:
            h = rt.pop() if rt else 0
            lt.append(w)
        hd, q = h, q2
    return q, lt[::-1], hd, rt[::-1]


A_, B_ = [0, 1, 0], [0, 1, 1]
pre = []
for x in [0, 0, 3, 0] + [2] * 138:                  # the wall (Q0 Q0), then real_C 140 = Q3 Q0 Q2 ...
    pre += (A_ if x >> 1 else B_) + (A_ if x & 1 else B_)
L = {}
for name, q, n in (('related', 'A', 773919), ('this', 'C', 775178)):
    s, lt, hd, rt = run(q, n)
    assert s == 'E' and lt == [] and hd == 0 and rt[:len(pre)] == pre, name
    L[name] = ''.join(map(str, rt[len(pre):]))
    print('%-7s machine after %d steps: start of a sweep, wall k = 2, pairs to the cut 140, then %d cells' % (
        name, n, len(L[name])))
i = 0
while L['this'][i] == L['related'][i]:
    i += 1
assert L['this'][:i] + L['this'][i + 4:] == L['related'], 'not one inserted word'
print('this machine = the related machine with %r inserted %d cells after the cut' % (L['this'][i:i + 4], i))
want = json.load(open(os.path.join(os.path.dirname(HERE), 'run', 'start349.json')))
same = (L['this'], L['related']) == (want['L_partner'], want['L_ours'])
print('run/start349.json: %s' % ('SAME' if same else 'DIFFERENT'))
