# Verification log

Every computation that reproduced part of this machine's run and was compared with its records. To add
an entry, run any part (see [`VERIFY.md`](VERIFY.md)) and send the date, who, the hardware, the command,
what it covered and the result.

| # | Date | By | Hardware | What ran | Covers | Result |
|---|---|---|---|---|---|---|
| 1 | Nov 30 – Dec 1, 2026 | shok-ing | 8 × RTX 5090, then 4 × RTX 5090 | The run: engine6 (W(24) with 9 table pairs, on 8 GPUs) to record 560,000, then engine7 (W(25) split over 4 GPUs) to the halt; the Python driver above pair 72 | blank tape → halt (records 0–671,837) | produced the records |
| 2 | Nov 2026 | shok-ing | — | An earlier, separate simulation from the blank tape | blank tape → bounce 108,086,391,056,892,252, 75,937,341,556,071,867,794,230,173,044,076,076 steps | equal to record 0, step count included |
| 3 | Dec 1, 2026 | shok-ing | 1 × RTX 5090 | The proved checker on the GPU output, from bounce 349 | blank tape → record 0 (384 periods of 4²⁴) | equal to record 0, step count included |
| 4 | Dec 1, 2026 | shok-ing | 1 × RTX 5090 | engine5 on W(24) instead of engine7 on W(25) (`check_log.py --mode w24`) | records 670,001 → halt, 5.15 × 10⁴¹ → 5.23 × 10⁴¹ steps | the same halting bounce, step count and final tape |
| 5 | Dec 1, 2026 | shok-ing | 4 × RTX 5090 | The proved checker on the GPU output of every record in which something reached the cut (`spot_check.py`) | 1,784 records across the whole run, among them contact and the only cut move | all equal to the records |
| 6 | Dec 1, 2026 | shok-ing | 1 × RTX 5090 | The proved checker on 13 records in which nothing reached the cut, and on the halting period with W(24), W(23) and W(22) | records 0, 1, 560,000 and 10 random ones; the halting period | all equal; the same halting step each time |
| 7 | Dec 1, 2026 | shok-ing | 1 × RTX 5090 | `check_log.py` with W(24) and tables, W(23), W(22), and W(20) without tables | records 0–40, 100–102, 1,000–1,010, 2,000–2,300, 560,000–560,012, 671,820–671,837 | all OK |

Entries 1–7 all use code from this repository, so they rule out hardware faults and nondeterminism in the
stretches they cover, not a bug common to all of them. Entries 3–7 cover about 4,000 of the 671,837
record-to-record transitions; the rest have been run once.
