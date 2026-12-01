# The Rocq proofs

`bash build.sh` (Rocq 9.x) checks all files and prints `Print Assumptions` for the main theorems
(`Assumptions.v`); every one is closed, with no axioms. Statements are about the machine as defined in
`TM.v`. The counter's pair rule is called the *stage* rule here, a pair a *stage*, and its four states
`Q0..Q3` are `bb`, `ba`, `ab`, `aa`.

| file | proves |
|---|---|
| `TM.v` | the machine: `delta`, a zipper tape (blank beyond the lists), `step`, `run n` |
| `Reach.v`, `Count.v` | `reaches`, `halts`; `halts_at n c`: after exactly n steps no transition applies (the busy beaver count is n + 1) |
| `Anchor.v` | from the blank tape, after 768,762 steps, the tape at bounce 348 |
| `Counter.v` | one pass of the head through the counter is one stage-rule update, for every pair of states and signal (`fwd_all`, `turn_all`, `ret_all`), with the cell windows involved as finite tables |
| `Wall.v` | the two ends of a sweep: the wall `b^w` sends `O0` (w odd) or `E` (w even) and grows by one block |
| `Visits.v` | the tape at bounce 348 in wall/counter/tail form; the tail's response to each of the first 160 signals that reach it |
| `Sweep.v`, `VisitSweep.v` | **one bounce is one counter update** (`sweep_turn`, `sweep_visit`); the first bounce, 349, by computation |
| `Hybrid.v` | the method of the CPU program as a Rocq function: counter states below a cut, the tape cell by cell above it, the cut moved left when the junction disturbs it and back right after; **sound**: if it reports a halt, the machine halts (`hrun2_halt`) |
| `ClockSweep.v`, `CountSweep.v`, `HybridCount.v` | the exact step count of a bounce from the counter's change alone: 26 per wall pair and per pair the signal reaches, plus 4 per change in the number of `a` blocks, minus 3 (`clock_turn`, proved with a potential that telescopes); and the counted version of `Hybrid.v` |
| `Period.v`, `PeriodLink.v` | the mathematics of skipping the low pairs: running bounce by bounce equals feeding the whole signal word pair after pair; the effect of a word on a pair is an affine map on 3 bits whose fourth power is the identity; so the lowest k pairs return after 4ᵏ bounces, for every k and every starting state, and each period sends up the same word |
| `Stream.v`, `Fallback.v` | the split between GPU pairs and CPU pairs: n bounces are the low pairs' n bounces plus the CPU processing the signals they send up, in order; a period where the cut would enter the GPU pairs is redone bounce by bounce |
| `EngineCount.v`, `RealCount.v` | the step count of a whole period from totals the GPU reports; **`machine_halts_at_if_engine`**: if this run reports a halt after m steps, the machine halts from blank after exactly 773,919 + m |
| `Tables.v` | the per-period summary tables of the first pairs above the base word are correct for any word (`level_return`, `scan_tiles`) |
| `Fold.v` | the stored half of the base word determines the whole word, at every depth (`base_walk`) |
| `OracleRun.v`, `OracleHalt.v` | **the GPU as an oracle**: a record claims only that these low pairs, fed these bounces, end in these states, send up these signals and are visited this often (`ok_claim`). The checker does the rest itself. **`machine_halts_oracle`**: if every record's claim holds and the checker reaches a halt, the machine halts from blank at exactly the step it reports |
| `Family30.v`, `Family33.v` | two shorter tapes of the same kind, used to test the extracted checker against the literal machine |
| `Extract.v` | extracts the checker to OCaml (`checker/oracle.ml`); `checker/driver.ml` is the hand-written part (parsing records, printing) |

## The checker

`build.sh` builds `checker/checker` when OCaml and zarith are installed. It reads records, one per
line: `nz V low code` (bounces covered, visits to the low pairs, their states after, and the signals
sent up: 0 `O0`, 1 `O1`, 2 `E`), starting at bounce 348, or makes them itself on the CPU (`make:P`,
records of P bounces). Examples:

```sh
checker/checker fam30 8 40 200000 18 make:256        # length-30 tape: halts after exactly 3671874324 steps
checker/checker fam33 8 40 200000 20 make:256        # length 33, whose junction disturbs the counter deeply
checker/checker real:150 8 40 200000 150 make:256    # the real machine from the blank tape (slow: CPU only)
```

The arguments after the start are the number of GPU pairs, two internal limits, and the cut. On the
real machine `make:` computes the GPU part on the CPU, far too slowly to reach the halt. For the run
itself, `state:FILE` starts from any configuration (a record of the run) and reads records made from
the engine's output; `sim/spot_check.py` does that for chosen periods of the run.
