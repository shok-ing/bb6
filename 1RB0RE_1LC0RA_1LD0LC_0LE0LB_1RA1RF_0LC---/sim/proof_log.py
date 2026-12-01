"""Checkpoint log of the production run, committed by a Merkle tree.

Every period boundary of the run gives one record: the complete state needed to continue (GPU
stage states, the contact simulator's abstract stages, literal tape and counters, the bounce
count) and the step count it implies. The run's outcome (HALT, or BOTTOM for a reset) is a last
record of its own. Records are encoded canonically (compact JSON with sorted keys, the tape packed
to bits), so a state always gives the same bytes. Their SHA-256 leaf hashes form a Merkle tree with
RFC 6962 hashing (leaf = H(0x00 || record), node = H(0x01 || left || right)), so one 32-byte root
commits to the whole run, and any record can be shown to belong to it with a short path of hashes.

check_log.py re-executes stretches of the run from these records and compares byte for byte.

Files in the log directory:
  records.bin   per record: uint32 length, then the zlib-compressed record
  index.bin     per record: uint64 offset of its entry in records.bin
  leaves.bin    per record: its 32-byte leaf hash
  roots.txt     one line per save: record count, Merkle root, bounce, step count, time

Usage:
  python proof_log.py DIR root              recompute every leaf and the root, compare with roots.txt
  python proof_log.py DIR show I            print record I
  python proof_log.py DIR path I [OUT]      write the inclusion proof of record I (JSON)
  python proof_log.py verify-path FILE      check an inclusion proof file against its root
"""
import hashlib, json, os, struct, sys, time, zlib
import numpy as np

HYB_KEYS = {'S0', 'C', 'cmax', 'delta', 'reup_margin', 'st', 'tape', 'V', 'H', 'dbits', 'corr', 'min_cut',
            'cut_moves', 'reups', 'activations', 'status', 'info', 'n0', 'clock0', 'bits_ref'}
SCALARS = ('S0', 'C', 'cmax', 'delta', 'reup_margin', 'V', 'H', 'dbits', 'corr', 'min_cut', 'activations',
           'n0', 'clock0', 'bits_ref', 'status', 'info')


# ------------------------------------------------------------------------- canonical records
def _plain(x):
    if x is None or isinstance(x, (bool, str)):
        return x
    if isinstance(x, (int, np.integer)):
        return int(x)
    if isinstance(x, dict):
        return {str(k): _plain(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [_plain(v) for v in x]
    raise TypeError('cannot encode %r in a record' % type(x))


def encode(rec):
    return json.dumps(_plain(rec), sort_keys=True, separators=(',', ':')).encode('ascii')


def decode(data):
    return json.loads(data.decode('ascii'))


def tape_enc(t):
    t = np.asarray(t, dtype=np.uint8)
    if len(t) and int(t.max()) > 1:
        raise ValueError('tape cell outside {0, 1}')
    nz = np.nonzero(t)[0]
    used = int(nz[-1]) + 1 if len(nz) else 0
    return dict(size=len(t), used=used, bits=np.packbits(t[:used]).tobytes().hex())


def tape_dec(d):
    t = np.zeros(d['size'], dtype=np.uint8)
    if d['used']:
        t[:d['used']] = np.unpackbits(np.frombuffer(bytes.fromhex(d['bits']), dtype=np.uint8))[:d['used']]
    return t


def state_record(index, ck, top):
    """Record of a period-boundary checkpoint (a Runner checkpoint dict)."""
    from stream_hybrid import StreamHybrid, bits_low, table_level
    h = ck['hyb']
    if set(h) != HYB_KEYS:
        raise ValueError('contact simulator state has fields %s; the record format knows %s'
                         % (sorted(h), sorted(HYB_KEYS)))
    hyb = {k: h[k] for k in SCALARS}
    hyb['st'] = list(h['st'])
    hyb['tape'] = tape_enc(h['tape'])
    # a cut move or re-abstraction is (where, old cut, new cut); `where` locates it inside a period
    # and is not part of the state, so only the cuts are kept
    hyb['cut_moves'] = [[m[1], m[2]] for m in h['cut_moves']]
    hyb['reups'] = [[m[1], m[2]] for m in h['reups']]
    B = ck['B']
    steps = StreamHybrid.restore(h, None, None).clock(ck['n'], ck['V_low'], bits_low(B, ck['gpu']))
    return dict(kind='state', index=index, top=top, B=B, gpu=list(ck['gpu']), n=ck['n'],
                bounce=348 + ck['n'], V_low=ck['V_low'],
                period=ck.get('period', 0) if table_level(B) else 0,   # only levels with tables use it
                hyb=hyb, steps=steps)


def record_ckpt(rec):
    """Runner checkpoint dict from a state record (inverse of state_record)."""
    assert rec['kind'] == 'state'
    h = dict(rec['hyb'])
    h['st'] = list(h['st'])
    h['tape'] = tape_dec(h['tape'])
    h['cut_moves'] = [(None, a, b) for a, b in h['cut_moves']]
    h['reups'] = [(None, a, b) for a, b in h['reups']]
    return dict(B=rec['B'], gpu=list(rec['gpu']), n=rec['n'], V_low=rec['V_low'], hyb=h, period=rec['period'])


def outcome_record(index, status, fh):
    """Record of the outcome: the bounce-level simulator (FastHybrid) at the halt or reset."""
    hi = fh.halt_info or {}
    return dict(kind='outcome', index=index, status=status, n=fh.n, bounce=348 + fh.n,
                halt_steps=hi.get('halt_steps'), halt_info=hi, clock=fh.clock, C=fh.C,
                min_cut=fh.min_cut, st=list(fh.st), tape=tape_enc(fh.tape))


# ------------------------------------------------------------------------------ Merkle tree
def leaf_hash(data):
    return hashlib.sha256(b'\x00' + data).digest()


def node_hash(left, right):
    return hashlib.sha256(b'\x01' + left + right).digest()


def _split(n):
    k = 1
    while k * 2 < n:
        k *= 2
    return k


def mth(leaves, lo=0, hi=None):
    """RFC 6962 Merkle tree hash of leaves[lo:hi]."""
    hi = len(leaves) if hi is None else hi
    n = hi - lo
    if n == 0:
        return hashlib.sha256(b'').digest()
    if n == 1:
        return leaves[lo]
    k = _split(n)
    return node_hash(mth(leaves, lo, lo + k), mth(leaves, lo + k, hi))


def audit_path(leaves, m, lo=0, hi=None):
    """RFC 6962 inclusion path of leaf m (counted from lo) in leaves[lo:hi]."""
    hi = len(leaves) if hi is None else hi
    n = hi - lo
    if n <= 1:
        return []
    k = _split(n)
    if m < k:
        return audit_path(leaves, m, lo, lo + k) + [mth(leaves, lo + k, hi)]
    return audit_path(leaves, m - k, lo + k, hi) + [mth(leaves, lo, lo + k)]


def verify_path(leaf, m, n, path, root):
    """RFC 9162 section 2.1.3.2."""
    if m >= n:
        return False
    fn, sn, r = m, n - 1, leaf
    for p in path:
        if sn == 0:
            return False
        if fn & 1 or fn == sn:
            r = node_hash(p, r)
            while not fn & 1 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = node_hash(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == root


# ---------------------------------------------------------------------------------- the log
class ProofLog:
    """readonly: for reading a log that may still be growing (no files are created or written,
    and a record being appended is not counted)."""

    def __init__(self, d, readonly=False):
        self.d, self.readonly = d, readonly
        self.p_rec, self.p_idx, self.p_leaf = (os.path.join(d, x) for x in ('records.bin', 'index.bin', 'leaves.bin'))
        self.p_roots = os.path.join(d, 'roots.txt')
        if readonly:
            if not os.path.exists(self.p_leaf):
                raise FileNotFoundError('no proof log in %s' % d)
        else:
            os.makedirs(d, exist_ok=True)
            for p in (self.p_rec, self.p_idx, self.p_leaf):
                open(p, 'ab').close()
        self._open()

    def _end(self, count):
        """Size of records.bin holding records 0..count-1 completely, or None if it does not."""
        if count == 0:
            return 0
        with open(self.p_idx, 'rb') as f:
            f.seek(8 * (count - 1))
            off = struct.unpack('<Q', f.read(8))[0]
        with open(self.p_rec, 'rb') as f:
            f.seek(off)
            b = f.read(4)
        end = off + 4 + struct.unpack('<I', b)[0] if len(b) == 4 else None
        return end if end is not None and end <= os.path.getsize(self.p_rec) else None

    def _complete(self):
        """Number of records whose leaf, index entry and record bytes are all on disk."""
        n = min(os.path.getsize(self.p_leaf) // 32, os.path.getsize(self.p_idx) // 8)
        while n and self._end(n) is None:
            n -= 1
        return n

    def _cut(self, count):
        end = self._end(count)
        for p, size in ((self.p_rec, end), (self.p_idx, 8 * count), (self.p_leaf, 32 * count)):
            if os.path.getsize(p) != size:
                with open(p, 'r+b') as f:
                    f.truncate(size)

    def _open(self):
        self.count = self._complete()
        if not self.readonly:
            # a crash between saves can leave the three files cut at different places (each is
            # buffered on its own); keep the complete records and drop the rest
            self._cut(self.count)
        self.rec_size = self._end(self.count)
        self.frontier = []
        for h in self.leaves():
            self._push(h)
        if not self.readonly:
            self.f_rec, self.f_idx, self.f_leaf = (open(p, 'ab') for p in (self.p_rec, self.p_idx, self.p_leaf))

    def _push(self, h):
        size = 1
        while self.frontier and self.frontier[-1][0] == size:
            _, left = self.frontier.pop()
            h, size = node_hash(left, h), size * 2
        self.frontier.append((size, h))

    def close(self):
        if not self.readonly:
            for f in (self.f_rec, self.f_idx, self.f_leaf):
                f.close()

    def append(self, data):
        z = zlib.compress(data, 9)
        leaf = leaf_hash(data)
        self.f_rec.write(struct.pack('<I', len(z)) + z)
        self.f_idx.write(struct.pack('<Q', self.rec_size))
        self.f_leaf.write(leaf)
        self.rec_size += 4 + len(z)
        self.count += 1
        self._push(leaf)
        return leaf

    def flush(self):
        for f in (self.f_rec, self.f_idx, self.f_leaf):
            f.flush()
            os.fsync(f.fileno())

    def truncate(self, count):
        """Drop records count.. (written after the last saved checkpoint)."""
        assert self.readonly is False and 0 <= count <= self.count
        self.flush()
        self.close()
        self._cut(count)
        self._open()

    def leaves(self):
        with open(self.p_leaf, 'rb') as f:
            b = f.read(32 * self.count)
        return [b[i:i + 32] for i in range(0, len(b), 32)]

    def leaf(self, i):
        with open(self.p_leaf, 'rb') as f:
            f.seek(32 * i)
            return f.read(32)

    def raw(self, i):
        """Bytes of record i, checked against its leaf hash."""
        if not 0 <= i < self.count:
            raise IndexError('record %d of %d' % (i, self.count))
        with open(self.p_idx, 'rb') as f:
            f.seek(8 * i)
            off = struct.unpack('<Q', f.read(8))[0]
        with open(self.p_rec, 'rb') as f:
            f.seek(off)
            ln = struct.unpack('<I', f.read(4))[0]
            data = zlib.decompress(f.read(ln))
        if leaf_hash(data) != self.leaf(i):
            raise RuntimeError('record %d does not match its leaf hash' % i)
        return data

    def record(self, i):
        return decode(self.raw(i))

    def root(self):
        if not self.frontier:
            return hashlib.sha256(b'').digest()
        r = self.frontier[-1][1]
        for _, h in reversed(self.frontier[:-1]):
            r = node_hash(h, r)
        return r

    def note_root(self, rec):
        """Append the current root to roots.txt (after flush)."""
        steps = rec.get('steps', rec.get('halt_steps'))
        line = '%d %s bounce %d steps %s %s\n' % (self.count, self.root().hex(), rec['bounce'], steps,
                                                 time.strftime('%Y-%m-%d %H:%M:%S'))
        with open(self.p_roots, 'a') as f:
            f.write(line)
            f.flush()
            os.fsync(f.fileno())
        return line

    def published(self):
        """(count, root bytes) from the last line of roots.txt, or None."""
        if not os.path.exists(self.p_roots):
            return None
        lines = [l for l in open(self.p_roots) if l.strip()]
        if not lines:
            return None
        c, r = lines[-1].split()[:2]
        return int(c), bytes.fromhex(r)


class RunRecorder:
    """The production run's side of the log: record 0 for the start, one per period, the outcome."""

    def __init__(self, plog, top):
        self.plog, self.top = plog, top

    def start(self, ck):
        rec = state_record(0, ck, self.top)
        self.plog.append(encode(rec))
        ck['proof_count'] = self.plog.count
        return rec

    def resume(self, ck):
        """Bring the log back to the saved checkpoint `ck` (drop records written after it)."""
        n = ck.get('proof_count')
        if n is None:
            raise RuntimeError('the saved checkpoint predates the proof log')
        if self.plog.count < n:
            raise RuntimeError('proof log has %d records, the checkpoint counts %d' % (self.plog.count, n))
        dropped = self.plog.count - n
        if dropped:
            self.plog.truncate(n)
        # compare under the top level that record was written with (a run may resume with a deeper
        # top level, e.g. 24 -> 25 with the split W25 base; later records carry the new one)
        top = self.plog.record(n - 1).get('top', self.top)
        if self.plog.raw(n - 1) != encode(state_record(n - 1, ck, top)):
            raise RuntimeError('last proof log record does not match the saved checkpoint')
        return dropped

    def period(self, c):
        rec = state_record(self.plog.count, c, self.top)
        self.plog.append(encode(rec))
        c['proof_count'] = self.plog.count
        return rec

    def outcome(self, status, fh):
        rec = outcome_record(self.plog.count, status, fh)
        self.plog.append(encode(rec))
        return rec

    def commit(self, rec):
        """Make the records durable and publish the root; call before saving a checkpoint."""
        self.plog.flush()
        return self.plog.note_root(rec)


# ------------------------------------------------------------------------------------- CLI
def main(argv):
    if len(argv) >= 2 and argv[0] == 'verify-path':
        p = json.load(open(argv[1]))
        data = bytes.fromhex(p['record_hex'])
        ok = verify_path(leaf_hash(data), p['index'], p['tree_size'], [bytes.fromhex(x) for x in p['path']],
                         bytes.fromhex(p['root']))
        print('record %d of %d is %sin the tree with root %s' % (p['index'], p['tree_size'], '' if ok else 'NOT ',
                                                                  p['root']))
        return 0 if ok else 1
    log = ProofLog(argv[0], readonly=True)
    cmd = argv[1]
    if cmd == 'root':
        leaves = log.leaves()
        for i in range(log.count):
            log.raw(i)                                  # raises if a record does not match its leaf
        root = mth(leaves)
        assert root == log.root()
        pub = log.published()
        print('%d records, every record matches its leaf hash; root %s' % (log.count, root.hex()))
        if pub:
            same = pub[0] == log.count and pub[1] == root
            print('published (roots.txt, last line): %d records, root %s: %s' % (
                pub[0], pub[1].hex(), 'MATCH' if same else
                ('earlier root, check with: path' if pub[0] < log.count else 'MISMATCH')))
            if pub[0] < log.count and mth(leaves[:pub[0]]) == pub[1]:
                print('  the published root is the root of the first %d records: MATCH' % pub[0])
        return 0
    i = int(argv[2])
    if cmd == 'show':
        print(json.dumps(log.record(i), indent=1, sort_keys=True))
        return 0
    if cmd == 'path':
        leaves = log.leaves()
        out = dict(index=i, tree_size=log.count, root=mth(leaves).hex(),
                   path=[h.hex() for h in audit_path(leaves, i)], record_hex=log.raw(i).hex())
        dst = argv[3] if len(argv) > 3 else 'record_%d_proof.json' % i
        json.dump(out, open(dst, 'w'), indent=1)
        print('wrote %s (%d hashes)' % (dst, len(out['path'])))
        return 0
    raise SystemExit(__doc__)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
