"""Production run of the real machine to its outcome: GPU counter (engine5, depth-24 base, six
table stages) streaming into the contact hybrid at stage 72, with exact descent on a halt or a
deep disturbance (stream_hybrid.Runner.drive).

Resumes from real_run_ckpt.pkl if present, otherwise from the checkpoint at bounce 348 + 384 * 4^24
(../run/start.json, record 0 of the proof log; sim/start.py recomputes it from the blank tape), or from
the checkpoint (a pickle) named by START_CK.
Writes real_run_log.txt (a line every 100 periods) and, at the end, real_run_result.txt.

Every period boundary is also appended to the proof log (proof/, see proof_log.py): the full state
as a canonical record, committed by a Merkle tree whose root is written to proof/roots.txt at every
save. check_log.py re-executes any stretch of the run from those records.

Output goes to ../work/ (work/proof/ for the log), or to the folder named by RUN_DIR.

Usage: python real_run.py [max_periods]
"""
import os, pickle, sys, time
from stream_hybrid import Runner, StreamHybrid, bits_low, TOP_B, load_protocol
from proof_log import ProofLog, RunRecorder, decode, record_ckpt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.environ.get('RUN_DIR') or os.path.join(os.path.dirname(HERE), 'work')
CK = os.path.join(OUT, 'real_run_ckpt.pkl')
LOG = os.path.join(OUT, 'real_run_log.txt')
RES = os.path.join(OUT, 'real_run_result.txt')
PROOF = os.path.join(OUT, 'proof')
S0, TOP = 72, TOP_B          # TOP: 24, or 25 with the split W25 base (BB6_TOP)
SAVE_EVERY, LOG_EVERY = int(os.environ.get("SAVE_EVERY", 2000)), int(os.environ.get("LOG_EVERY", 100))


def log(msg):
    line = time.strftime('%Y-%m-%d %H:%M:%S ') + msg
    print(line, flush=True)
    with open(LOG, 'a') as f:
        f.write(line + '\n')


def save(ck):
    tmp = CK + '.tmp'
    with open(tmp, 'wb') as f:
        pickle.dump(ck, f)
    os.replace(tmp, CK)


def main():
    max_periods = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 40
    os.makedirs(OUT, exist_ok=True)
    proto, base = load_protocol()
    rec = RunRecorder(ProofLog(PROOF), TOP)
    if os.path.exists(CK):
        ck = pickle.load(open(CK, 'rb'))
        dropped = rec.resume(ck)
        log('resume from saved checkpoint at bounce %d (B=%d), proof log at %d records%s' % (
            348 + ck['n'], ck['B'], rec.plog.count,
            ', dropped %d written after that save' % dropped if dropped else ''))
    else:
        if rec.plog.count:
            raise SystemExit('%s holds a proof log but there is no checkpoint; move it away first' % PROOF)
        if os.environ.get('START_CK'):
            ck = pickle.load(open(os.environ['START_CK'], 'rb'))
        else:
            ck = record_ckpt(decode(open(os.path.join(os.path.dirname(HERE), 'run', 'start.json'), 'rb').read().strip()))
        r0 = rec.start(ck)
        line = rec.commit(r0)
        # save the start as a checkpoint at once: record 0 is already on disk, and a run that
        # failed before its first periodic save would otherwise refuse to restart
        save(ck)
        log('start from the verified checkpoint at bounce %d; proof log record 0, root %s' % (
            348 + ck['n'], line.split()[1]))
    run = Runner(S0, proto, base, log=log)
    state = dict(count=0, t0=time.time(), n0=ck['n'], last=None)

    def on_period(c, h):
        r = rec.period(c)
        state['count'] += 1
        state['last'] = r
        if c['B'] == TOP and state['count'] % LOG_EVERY == 0:
            full = [3] + [2] * (TOP - 1) + c['gpu'] + h.st
            top = max(i for i, s in enumerate(full) if s != 2)
            rate = (c['n'] - state['n0']) / max(1e-9, time.time() - state['t0'])
            log('period %d  bounce %.4e  cut %d (min %d, moves %d, reups %d)  activations %d  escapes %d  '
                'top abstract stage %d  %.3e bounces/s' % (c['period'], 348 + c['n'], h.C, h.min_cut,
                len(h.cut_moves), len(h.reups), h.activations, h.H, top, rate))
        if state['count'] % SAVE_EVERY == 0:
            line = rec.commit(r)             # records on disk before the checkpoint that counts them
            save(c)
            log('saved at record %d, root %s' % (rec.plog.count - 1, line.split()[1]))

    r, x = run.drive(ck, TOP, max_periods, on_period=on_period)
    if r == 'DONE':
        x['proof_count'] = rec.plog.count
        line = rec.commit(state['last'] or rec.plog.record(rec.plog.count - 1))
        save(x)
        h = StreamHybrid.restore(x['hyb'], proto, base)
        steps = h.clock(x['n'], x['V_low'], bits_low(x['B'], x['gpu']))
        log('stopped after the requested periods at bounce %d, steps %d; proof log %d records, root %s' % (
            348 + x['n'], steps, rec.plog.count, line.split()[1]))
        return
    fh = x
    ro = rec.outcome(r, fh)
    line = rec.commit(ro)
    msg = '%s during bounce %d (counted from the blank tape)' % (r, 348 + fh.n)
    if r == 'HALT':
        msg += '; halting step count %s' % (fh.halt_info or {}).get('halt_steps')
    log(msg)
    with open(RES, 'w') as f:
        f.write(msg + '\n')
        f.write('cut %d, min cut %d, cut moves %d\n' % (fh.C, fh.min_cut, len(fh.cut_moves)))
        f.write('proof log: %d records, Merkle root %s\n' % (rec.plog.count, line.split()[1]))
    pickle.dump(dict(status=r, n=fh.n, clock=fh.clock, halt_info=fh.halt_info, st=fh.st, C=fh.C,
                     tape=fh.tape), open(os.path.join(OUT, 'real_run_final.pkl'), 'wb'))


if __name__ == '__main__':
    main()
