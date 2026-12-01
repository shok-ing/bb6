# `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` halts

**Result.** This BB(6) holdout halts from the blank tape, after

**522,975,366,622,261,878,650,607,520,574,962,508,840,246 steps** (≈ 5.23 × 10⁴¹, counting the halting
step; the records and logs count the steps before it, …,840,245).

| | |
|---|---|
| Machine | `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` |
| Halts | during bounce 283,650,751,296,585,167,871, in state F reading 1 |
| Found by | an exact simulation, GPU and CPU, from the blank tape to the halt, Nov 30 – Dec 1 2026, on rented RTX 5090s |
| Proved in Rocq (no axioms) | a checker program that matches the machine: a halt it reports is a halt of the machine, at exactly the step it reports (`machine_halts_oracle`) |
| Not proved | that the GPU-optimized code that ran is equivalent to that checker (see [Trust](#trust)) |
| Records | 671,838 records of the complete state, one per period of 4²⁴ or 4²⁵ bounces, each re-runnable on its own |
| Checked | see [`VERIFICATION.md`](VERIFICATION.md) |

## How the machine works

Write `a = 010` and `b = 011` for two 3-cell blocks. A **bounce** is a sweep of the head from the left
end of the tape to the right and back; bounce n starts when the head, in state E, first reaches a cell
further left than before. From bounce 346 on, the tape at the start of every bounce is

```
0^inf <E  b^w  P_0 P_1 ... P_(k-1)  (ab)^g  T_v  0^inf
          wall      counter         unused  tail
```

* The **wall** `b^w` grows by one block per bounce.
* The **counter** is a row of k pairs of blocks, each `bb`, `ba`, `ab` or `aa`.
* The unused pairs are `ab`. The **tail** `T_v` is a fixed word that depends only on how often a
  signal has reached it (v).

In each bounce the head carries a signal across the wall into the counter: `O0` when w is odd, `E`
when it is even. Each pair updates and either passes a signal on or stops it, and the head turns
back where it stops:

| signal in | pair `xy` becomes | passes on |
|---|---|---|
| `O0` | unchanged | `O1` if y = a, `O0` if y = b |
| `O1` | x flipped | if x was a: `O1` if y = a, `O0` if y = b; if x was b: nothing |
| `E`  | if x = a, y flipped | if x = b: `E`; if x = a: `E` if y was a, nothing if y was b |

This is a counter. The lowest k pairs are back in the same state every 4ᵏ bounces, having passed 3ᵏ
signals up, so the counter gains a pair each time the bounce count grows by about 4/3. Unused
`ab` pairs follow the same rule, and are how the counter grows. An `O0` passes every pair, so
sometimes it gets through the whole counter to the tail, which then grows by a fixed rule into the
unused pairs, about two pairs every nine such visits.

So the unused pairs are eaten from both sides. They ran out at about bounce 1.1 × 10²⁰. At bounce
1.543 × 10²⁰ a carry ran up the whole counter into the tail for the first time (**contact**), and
left four pairs at the junction that are neither counter nor tail. Later signals that reached the top
kept running into that junction, and at bounce 2.837 × 10²⁰ (1.84 times the contact bounce) one of
them ended in state F on a 1, the machine's undefined transition.

Shorter tapes of the same kind (`0^inf <E b^3 aa (ab)^(L-1) 0 (01)^106 0^inf`, which is what this
machine's tape becomes after its 108th visit, with L = 187) halt at their first contact for every L
from 30 to 120, at 1.0 to 23.8 times their contact bounce.

## How it was computed

* **Skip the low pairs.** The lowest B pairs repeat every 4ᴮ bounces and pass the same word of
  signals up in every period. That word, W(B), is computed once: 3²⁴ ≈ 2.8 × 10¹¹ signals for
  B = 24, stored as a bit walk of which only the first half is kept (23.5 GB; the second half is its
  complement), and 3²⁵ for B = 25 (70.6 GB, split over four GPUs).
* **GPU: pairs B to 71.** Each period the GPU feeds W(B) through them, 32 signals at a time
  bit-sliced; the first 6 to 9 pairs above B take their state from per-period summary tables.
* **CPU: pairs 72 and up.** What leaves pair 71 is streamed to a program that keeps pairs 72 to 139
  as states and runs the tape from pair 140 on cell by cell, including the junction with the tail.
  The wall's length and the step count follow from formulas (the step-count formula is proved in Rocq).
* **The end.** When the CPU program reports a halt inside a period, that period is run again at
  smaller B (25, 24, 20, 16) to find the 4¹⁶ bounces it happened in, those are run bounce by bounce,
  and the last bounce cell by cell. Its 2.8 × 10²¹ steps up to the halt are mostly the crossing of
  the wall, so it is run with three short walls of the same parity and extrapolated: exact, because
  the cost is checked to grow by the same amount per wall block.
* **The run.** Records 0 to 560,000 (periods of 4²⁴ bounces) on 8 GPUs, records 560,001 to 671,836
  (periods of 4²⁵) on 4 GPUs at 7.2 × 10¹⁵ bounces per second, then the halt.

## Trust

**Proved:** a checker program, written in Rocq and extracted to OCaml, matches the machine: if
it reports a halt after m steps from bounce 349, the machine halts from the blank tape after exactly
773,919 + m steps (`machine_halts_oracle`, Rocq 9, no axioms, [`rocq/`](rocq)). It does what the run
does, counter states below a cut and the tape cell by cell above it, with the step count from a proved
formula. For the lowest pairs it takes, period by period, the claim that these pairs, fed these
bounces, end in these states and send up these signals, and checks everything else itself. The
mathematics the GPU relies on (periods, summary tables, the half-stored base word) is proved too.

**Not proved:** that the GPU-optimized code that ran, the CUDA engines and the Python driver in
[`sim/`](sim), is equivalent to that checker. What supports it:
* the checker itself, run on the GPU's output from a record, reaches the next record exactly (wall,
  lowest pairs, tape, step count) for every one of the 1,784 periods in which something reached the
  cut, the only periods in which the cell-level part does anything (among them contact and the run's
  only cut move), and for a dozen plain ones ([`sim/spot_check.py`](sim/spot_check.py)); on the
  halting period it halts at the same step, computing the last bounce with its own proved formula
  instead of the extrapolation;
* the driver matched the checker's step count at 400 record boundaries of this machine (to bounce
  102,748), and the literal machine's halting step on shorter tapes of the same kind;
* the base words are reproducible from the counter rule and checked by hash;
* the last stretch (records 670,001 to the halt, 7,300 periods of 4²⁴) was re-run with `engine5` on
  W(24) instead of `engine7` on W(25): same halting bounce, step count and final tape.

The checker has not been run over every period: in the other 670,000 nothing reaches the cut, and
checking them too needs the GPU's signal stream for each one, which the records do not keep, so it
means re-running the GPU part (about 70 GPU-hours).

**Hardware faults:** a bit flip during the run would make exactly one record disagree with a re-run
of the record before it. Every transition can be re-run on its own ([`VERIFY.md`](VERIFY.md)), but
ruling a flip out means re-running all 671,837 of them (about 75 hours of one RTX 5090, splittable
over any number of GPUs, which can be 16 or 8 GB cards with a smaller base word); so far about 3,600
have been re-run, all matching: the last 1,836, and the 1,784 in which something reached the cut.

## Files

| Path | Contents |
|---|---|
| [`VERIFY.md`](VERIFY.md) | how to check each part, from one minute to the whole run |
| [`VERIFICATION.md`](VERIFICATION.md) | every check of the run so far |
| [`rocq/`](rocq) | the Rocq proofs, the build script and the extracted checker's driver |
| [`sim/`](sim) | the program that ran (Python and numba), and the checks `check_log.py` and `spot_check.py` |
| [`gpu/`](gpu) | the CUDA engines that ran, base-word generation and hashes |
| [`run/`](run) | the result, the first record, and the checksums of the release files |

The records (proof log, 315 MB) and the run's own logs are attached to this machine's
[release](https://github.com/shok-ing/bb6/releases/tag/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---v1).

Thanks to dfgih for early analysis of this machine ([discussion](https://discordapp.com/channels/960643023006490684/1239205785913790465/1573465028009398333)).
