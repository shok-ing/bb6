# Verification log

Every computation that reproduced part of this machine's run and was compared with its records. To add
an entry, run any part (see the "Check it" section of the [README](README.md)) and send the date, who,
the hardware, the command, what it covered and the result.

| # | Date | By | Hardware | What ran | Covers | Result |
|---|---|---|---|---|---|---|
| 1 | Dec 1, 2026 | shok-ing | 1 × RTX 5090, then 4 × RTX 5090 | The run: the proved checker from bounce 350 to record 0 of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` (`sim/to_record0.py`), then through the 1,785 periods of that machine's run in which something reached its cut (`sim/pass.py`), then this machine's own run with the production driver (W(25) split over 4 GPUs, 4.7 hours) | blank tape → halt | produced the pass log and the records |
| 2 | Dec 1, 2026 | shok-ing | 1 × RTX 5090 | Direct simulation from the blank tape (`sim/start.py`), the tails visit by visit (`sim/goodpair.py`), and the proved checker on both machines: this machine's run is the run of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` with one inserted word | blank tape → bounce 2.674 × 10¹⁴, about 4.65 × 10²⁹ steps, where the two runs part | matches up to there |
| 3 | Dec 1, 2026 | shok-ing | 1 × RTX 5090 | `sim/to_record0.py` again | bounce 350 → record 0 of `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` | the same configuration and step count |
| 4 | Dec 1, 2026 | shok-ing | 1 × RTX 5090 | The proved checker on its halting period, with engine5 on W(20) and W(16) and the last 2.6 × 10⁹ bounces of the pairs on the CPU, instead of engine7 on W(25) (`spot_check.py records halt`); its proof log against its root | the last period, 1.0477 × 10⁴² steps; records 0–104,646 | the same halting step; all records match the root |

Entries 1–4 all use code from this repository, so they rule out hardware faults and nondeterminism in the
stretches they cover, not a bug common to all of them. The 104,645 record-to-record transitions of its
own run have otherwise been run once.
