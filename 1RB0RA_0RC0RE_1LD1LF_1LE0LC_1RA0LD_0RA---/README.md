# `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` halts

**Result.** This BB(6) holdout halts from the blank tape, after

**1,047,664,076,384,998,016,388,098,204,077,682,431,819,579 steps** (≈ 1.05 × 10⁴², counting the halting
step; the records and logs count the steps before it, …,819,578).

| | |
|---|---|
| Machine | `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` |
| Halts | during bounce 401,471,155,470,246,803,280, in state F reading 1 |
| Same table as | [`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`](../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---), mirrored and started in another state |
| Found by | the run of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` up to its halt, then this machine's own run on 4 RTX 5090s for 4.7 hours, Dec 1 2026 |
| Proved in Rocq (no axioms) | the checker program of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` applies to this machine unchanged (`partner_halts_oracle`) |
| Not proved | that the GPU-optimized code is equivalent to that checker |
| Records | 104,647 records of its own run, and the log of the 1,785 checker runs before it |
| Checked | see [`VERIFICATION.md`](VERIFICATION.md) |

## Its relation to `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`

Mirrored, with its states renamed A B C D E F → C D E A B F, this machine's table is the table of
`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`, started in state C instead of A. From the blank tape both
build the same wall and counter (that machine's README describes them). At bounce 348 of
`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` this machine is at its bounce 349, and its tape is the same
with `1010` inserted 24 cells from the right end, inside the long `1010…` stretch at the end of the
tail. Everything below the tail is the same, bounce for bounce, so the GPU part of that machine's run is
the GPU part of this machine's run too.

The tails do not stay that way. For 100 visits this tail is the tail of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` with the inserted word,
which moves about 1.3 cells left per visit; at visit 101 it reaches the active left end of the tail and the
tails part (`sim/goodpair.py`): at bounce 2.674 × 10¹⁴, after about 4.65 × 10²⁹ steps. From visit 102
the tail of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` eats into the unused pairs while this one waits,
and over the next visits this one stays up to two pairs behind. So the halting questions of the two
machines are not tied together: both halt, at different times.

## How it was computed

1. **Through the run of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`.** Only the cells above the cut
   differ, and those are touched only in the periods in which a signal reaches the cut: 1,785 of that
   run's 671,837. For each, the GPU output of that period (the same for both machines) was made once,
   and the proved checker ran this machine's configuration: that machine's counter below the cut, this
   machine's own cells above it, carried from period to period. Every time, this machine's pairs below
   the cut came out equal to that machine's, so the two counters really are the same through the whole
   stretch (`sim/pass.py`). Only 88 periods touched the part of the tape that differs. No halt.
2. **On its own.** From the end of that stretch (the period in which
   `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` halts), this machine's own run: the production driver in
   that machine's folder (W(25) split over 4 GPUs), from a checkpoint built from the checker's state
   (`sim/make_ck.py`), with its own proof log. It halted after 4.7 hours, at bounce 4.01 × 10²⁰. The end
   was located as in any run of that driver: W(25), W(24), W(20), W(16), single bounces, and the last
   bounce cell by cell.

## Trust

Rocq proves the checker program faithful to the machine (`rocq/Partner.v`: the mirror lemma, this
machine's start reached in exactly 775,178 steps by computation, then the theorem of
`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`), and the GPU-optimized code that ran is not proved
equivalent to it. Part 1 above ran the proved checker itself on the GPU output; part 2 ran the
production driver, and the proved checker redid its halting period.

## Check it

From this folder, after the setup in `../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` (its `VERIFY.md`: the
proofs, the engines, and its records in its `records/`):

```sh
M=../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---
bash rocq/build.sh                   # Partner.v with the proofs in $M: "Closed under the global context"
python3 sim/start.py                 # its start from the blank tape: the tape of $M with 1010 inserted, SAME
python3 sim/goodpair.py              # the two tails visit by visit: one word apart until visit 101
python3 sim/to_record0.py            # both machines to record 0 of $M through the checker (one GPU, 15 min)
tar xf partner_proof_log.tar         # from this machine's release: records/
python3 $M/sim/proof_log.py records root
python3 $M/sim/spot_check.py records halt --base 23                # the halt: SAME
python3 $M/sim/check_log.py records --from 0 --to 2000 --mode w23  # any range; w24 / w23 / w22 by card
```

Part 1 (`sim/pass.py`) needs the GPU output of the 1,785 periods: about 12 hours on one RTX 5090, or 2 on
four (one `produce` per GPU, one `consume`). Its log is in this machine's release
(`partner_logs.tar`).

## Files

| Path | Contents |
|---|---|
| [`VERIFICATION.md`](VERIFICATION.md) | every check of this machine's run so far |
| [`rocq/`](rocq) | `Partner.v` and a build script (it compiles the proofs of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` with it) |
| [`sim/`](sim) | the scripts of the two parts above; they use the code, engines and records in `../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` |
| [`run/`](run) | the result, the configurations at the start and at the hand-overs, the list of periods, checksums |

The proof log of its own run (104,647 records) and the logs are attached to this machine's
[release](https://github.com/shok-ing/bb6/releases/tag/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---v1).

Thanks to fractal-geometry-explorer for showing the equivalence of this machine with
`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`
([busy-beaver-explorer PR 282](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/282)),
which held up to about 4.65 × 10²⁹ steps but broke after that, so this machine had to be simulated on its
own past that point.
