# How to check it

Commands run from this folder (`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/`).

## 1. The proofs (Rocq 9.x, under a minute)

```sh
bash rocq/build.sh
```

It compiles the 27 files in a temporary folder and prints the assumptions of the main theorems:
five lines `Closed under the global context`. With OCaml and zarith installed it also builds the
extracted checker, `rocq/checker/checker`. Check the checker against the literal machine's step count
on a shorter tape (length 30, see the README):

```sh
rocq/checker/checker fam30 8 40 200000 18 make:256     # ... halts after exactly 3671874324 steps
```

What to read: `delta` in [`rocq/TM.v`](rocq/TM.v) (the machine), `machine_halts_oracle` in
[`rocq/OracleHalt.v`](rocq/OracleHalt.v) (the main theorem), `ok_claim` in
[`rocq/OracleRun.v`](rocq/OracleRun.v) (what the GPU is trusted for). [`rocq/README.md`](rocq/README.md)
lists what each file proves.

## 2. The records (Python 3, about two minutes)

Download `proof_log.tar` from this machine's [release](https://github.com/shok-ing/bb6/releases/tag/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---v1) and check
it against [`run/SHA256SUMS`](run/SHA256SUMS):

```sh
sha256sum -c run/SHA256SUMS --ignore-missing
tar xf proof_log.tar                                   # records/: records.bin, index.bin, leaves.bin, roots.txt
python3 sim/proof_log.py records root                  # every record against its hash, and the root
python3 sim/proof_log.py records show 671837           # the outcome record
```

Each record is the complete state at a period boundary: the GPU pairs, the CPU pairs, the cell-level
tape above the cut, the bounce and the step count. Record 0 is bounce 108,086,391,056,892,252
(period 384 of 4²⁴ bounces after the start of bounce 348), records 1 to 560,000 follow at every period
of 4²⁴ bounces, records 560,001 to 671,836 at every period of 4²⁵, and record 671,837 is the halt.
Record 0 is `run/start.json`.

## 3. Re-run any part of the run (one GPU with 8 GB or more)

Python 3 with numpy and numba, CUDA 12.8 or later. First build the engines and one base word with its
tables, the largest your card holds (each file is checked against `gpu/base_hashes.sha256`):

| Card | Setup | Check with | Per period of 4²⁴ on an RTX 5090 | Whole log on an RTX 5090 |
|---|---|---|---|---|
| 32 GB or more | `bash gpu/setup.sh` (W24, 23.5 GB; about 30 min) | `--mode w24`, or `same` for records 0–560,000 | 0.26 s | about 75 h |
| 16 GB | `bash gpu/setup.sh 23` (W23, 7.8 GB) | `--mode w23` | 0.33 s | about 90 h |
| 8 GB | `bash gpu/setup.sh 22` (W22, 2.6 GB) | `--mode w22` | 0.56 s | about 160 h |

The engine uses about 13 GB with W23 and 6 GB with W22. Other cards are slower in proportion to their
integer throughput: by estimate an RTX 5080 does about 5% of the log overnight, a 4070 Ti Super about
2%, a 3070 or 4060 on W22 about 0.4%. Set `ARCH` for older cards (`ARCH=sm_89` for RTX 40xx,
`sm_86` for 30xx); only the RTX 5090 has been tested. Then:

```sh
python3 sim/start.py                   # record 0 again, from the blank tape: SAME (32 GB cards, about 2 minutes)
python3 sim/check_log.py records --from 0 --to 2000 --mode w23                    # any range, any word
python3 sim/check_log.py records --from 670001 --to 671837 --mode w23             # the end, through the halt
python3 sim/check_log.py records --sample 20 --len 5 --mode w22                   # 20 random stretches
```

Each record is run as 4, 16 or 64 periods of the smaller word and compared byte for byte with the log
at every record boundary (the period label is taken from the log; the engine checks the period's table
class when it starts). If the GPU also drives a display, set `BB6_ENGINE_ARGS="--fast-tiles 131072"`
for W24 (a smaller buffer; same results), or the engine spills into system memory and slows down. A
range starts from its first record alone, so ranges are independent and can be split over any number
of machines. Each pays a few seconds of engine start-up (about 30 s for W24). The whole log is about
1.0 × 10⁶ periods of 4²⁴. It ends `all OK`, or names the first record that differs and how.

Through the proved checker:

```sh
python3 sim/spot_check.py records 547839 671579 rand:10 halt --base 23
```

For each chosen record the GPU re-runs the stretch to the next record and outputs what the records do
not keep: every signal entering pair 72, the visit count, and the end states of the lowest 72 pairs.
The checker extracted from Rocq (`rocq/checker/checker`, from `bash rocq/build.sh`) starts from the
record's configuration, trusts only that output, does everything above pair 72 itself, and must reach
the next record's configuration (wall, lowest pairs, cells from pair 72 on) after exactly the steps
between them. `halt` does the last period: GPU periods down to 4¹⁶ bounces, the remaining 1.2 × 10⁹
bounces of the lowest pairs on the CPU from the pair rule, and the halting bounce by the checker's own
formula; it must give the run's step count. `--base` is 24, 23 or 22 as above; about 10–25 s per
record and a minute for `halt`. Record 547,839 is the contact period, 671,579 the run's only cut move.
All 1,784 records in which something reached the cut have been checked this way: all the same.

Useful independent checks:
* `--mode w24`, `w23` and `w22` run the last 111,837 records on a different base word and engine from
  the run (W(25) split over four GPUs, `engine7`).
* `--mode w20` runs records 0 to 560,000 as 256 periods of 4²⁰ each: a base word with no summary
  tables, a different computation of the same bounces (about 4 s per period; any GPU).
* The base words depend only on the counter rule. `gpu/make_w16.py` computes W(16) from the rule on
  the CPU; W(20) to W(25) are captured from the engine, and each larger one can be captured from a
  smaller one (W(24) from W(23) gives the same file). Their hashes are in `gpu/base_hashes.sha256`, so
  any other implementation can be compared with them.
* `python3 sim/hybrid.py 12 20000` runs the cell-level part against the literal machine for 20,000
  bounces and recomputes the step counts in `sim/protocol.json`.

## 4. The whole run (about 11 hours on 4 RTX 5090s)

```sh
BB6_TOP=25 bash gpu/setup.sh
BB6_TOP=25 BB6_ENGINE=$PWD/gpu/engine7 \
BB6_ENGINE_ARGS="--gpus 4 --slice --kc 8 --slack 0.15 --fast-tiles 269348" \
  python3 sim/real_run.py
```

It starts from `run/start.json`, writes its log, checkpoints and proof log to `work/`, and resumes from
the last checkpoint when restarted. It ends with `work/real_run_result.txt` as in
[`run/real_run_result.txt`](run/real_run_result.txt). With `BB6_TOP=24` (the default) it runs on one GPU
with `engine5` instead, in about 75 hours. The run that made the records used `engine6` on 8 GPUs
(`--gpus 8 --kc 9`) to record 560,000; `engine7` is `engine6` with the base split over the GPUs.
