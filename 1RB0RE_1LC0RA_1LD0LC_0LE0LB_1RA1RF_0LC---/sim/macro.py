"""Run-length block simulator (exact) for configurations with huge uniform runs, e.g. the
wall b^n with n ~ 1e20. Blocks are 3 cells, aligned so that the counter's a/b blocks are
single blocks. A run of identical blocks that the head crosses in a fixed state (same
state and direction out as in) is crossed in one step ("shift rule").

Used for: the exact final partial bounce at a halt (exact step count), and the wall sweep
of a reset."""
from functools import lru_cache

# machine: state -> (write, move, next) for symbol 0 / 1 ; next None = HALT
TM = {
    0: ((1, 1, 1), (0, 1, 4)),   # A
    1: ((1, -1, 2), (0, 1, 0)),  # B
    2: ((1, -1, 3), (0, -1, 2)), # C
    3: ((0, -1, 4), (0, -1, 1)), # D
    4: ((1, 1, 0), (1, 1, 5)),   # E
    5: ((0, -1, 2), None),       # F (reading 1 halts)
}
BS = 3


@lru_cache(maxsize=None)
def cross(state, block, d):
    """Head enters `block` (tuple of 3 bits) moving d (+1 from the left, -1 from the right).
    Returns (new_block, exit_dir, exit_state, steps) or ('HALT', pos, state, steps)."""
    cells = list(block)
    pos = 0 if d == 1 else BS - 1
    steps = 0
    q = state
    seen = set()
    while 0 <= pos < BS:
        key = (q, pos, tuple(cells))
        if key in seen:
            return ('LOOP', pos, q, steps)
        seen.add(key)
        rule = TM[q][cells[pos]]
        if rule is None:
            return ('HALT', pos, q, steps)
        w, m, nq = rule
        cells[pos] = w
        pos += m
        q = nq
        steps += 1
    return (tuple(cells), 1 if pos >= BS else -1, q, steps)


class Tape:
    """left: list of [block, count] (top = nearest the head); right: same.
    The head sits between left[-1] and right[-1], facing `d`."""

    def __init__(self, left_runs, right_runs, state, d):
        self.L = [list(r) for r in left_runs]
        self.R = [list(r) for r in right_runs]
        self.q = state
        self.d = d
        self.steps = 0
        self.halted = None

    @staticmethod
    def _push(stack, block, count):
        if stack and stack[-1][0] == block:
            stack[-1][1] += count
        else:
            stack.append([block, count])

    @staticmethod
    def _pop_one(stack):
        if not stack:
            return (0, 0, 0)
        stack[-1][1] -= 1
        b = stack[-1][0]
        if stack[-1][1] == 0:
            stack.pop()
        return b

    def step(self):
        """One macro step. Returns False on halt."""
        src = self.R if self.d == 1 else self.L
        dst = self.L if self.d == 1 else self.R
        if src:
            block, count = src[-1]
        else:
            block, count = (0, 0, 0), 10 ** 30  # blank tape is an infinite run
        res = cross(self.q, block, self.d)
        if res[0] in ('HALT', 'LOOP'):
            self.halted = res
            self.steps += res[3]
            return False
        nb, ed, nq, s = res
        if ed == self.d and nq == self.q and count > 1:
            # shift rule: cross the whole run
            if src:
                src.pop()
            else:
                raise RuntimeError('shift over infinite blank run')
            self._push(dst, nb, count)
            self.steps += s * count
            return True
        self._pop_one(src) if src else None
        if ed == self.d:
            self._push(dst, nb, 1)
        else:
            self._push(src, nb, 1)
        self.q = nq
        self.d = ed
        self.steps += s
        return True


A_BLK = (0, 1, 0)
B_BLK = (0, 1, 1)


def bounce_tape(wall_len, stage_states, right_bits):
    """Configuration at a bounce: head on the leading 0 in state E, then b^wall_len, then the
    pairs of `stage_states`, then the literal `right_bits` (from the first cell of the next
    pair). The first literal step (E reads 0: write 1, move right, -> A) is applied, so the
    head is at a block boundary entering the first wall block moving right."""
    right = []
    for s in stage_states:
        x, y = s >> 1, s & 1
        right.append(A_BLK if x else B_BLK)
        right.append(A_BLK if y else B_BLK)
    rb = list(right_bits) + [0] * ((-len(right_bits)) % 3)
    for i in range(0, len(rb), 3):
        right.append(tuple(rb[i:i + 3]))
    while right and right[-1] == (0, 0, 0):
        right.pop()
    # stacks: top = nearest the head, so the right stack is reversed
    R = []
    for blk in reversed(right):
        Tape._push(R, blk, 1)
    Tape._push(R, B_BLK, 0) if False else None
    R.append([B_BLK, wall_len]) if wall_len > 0 else None
    # merge if the first pair block is also b (wall and pairs are separated by an 'a' in
    # practice since stage 0 has x=1, but keep it general)
    if len(R) >= 2 and R[-1][0] == R[-2][0]:
        c = R.pop()[1]
        R[-1][1] += c
    L = [[(0, 0, 1), 1]]
    t = Tape(L, R, 0, 1)   # state A, moving right
    t.steps = 1
    return t


def run_to_halt(t, max_macro=10 ** 7):
    for _ in range(max_macro):
        if not t.step():
            return t.halted, t.steps
    return None, t.steps
