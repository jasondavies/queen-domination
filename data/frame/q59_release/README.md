# Verify the domination number of the 59 × 59 board

The release certifies **γ(Q₅₉) = i(Q₅₉) = 31**. It checks an explicit independent 31-queen dominating set and gives a computer-assisted exclusion of every 30-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 13.8 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q59_independent_31.json](../q59_independent_31.json) gives a centrally symmetric, monochromatic, interior-only (`[1..57]²`) independent dominating set of 31 queens (31 distinct rows, columns, difference diagonals and sum diagonals covering all 3,481 squares).
2. **Global orthodox exclusion.** Every orthodox 30-queen placement on $Q_{59}$ (occupying all 30 even lines or all 29 odd lines on each axis) falls into one of six exhaustive profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`). Two separately written diagonal-moment enumerators ([odd_orthodox_moments.py](../../../code/frame/odd_orthodox_moments.py) branching on omitted differences, and [check_q51_orthodox_independent.py](../../../code/frame/check_q51_orthodox_independent.py) via closure unions from omitted sums) both find **0** compatible moment keys in ~1–1.7 s. Every remaining 30-queen cover is therefore non-orthodox and has colour split $14+16$ or $15+15$ ($z_0 \in \{14, 15, 16\}$).
3. **Geometric census and whole-root symmetry.** Starting from the 849,031 admissible cases on canonical frame rectangles, Proposition 2.1 excludes 641,849 and the distinct-missing-diagonal / corner-capacity refinement ([odd_census.py](../../../code/frame/odd_census.py)) excludes a further 17,407 (659,256 total), leaving 189,775 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 11,520 cases to **178,255** canonical representatives.
4. **Arithmetic exclusions and SAT refutations.**
   - **`arith-colour-q59` (17,104 roots):** Non-square `d4` cases whose colour-specific perimeter waste balance has zero feasible splits (`is_colour_arith_excluded` in [odd_enc_q59.py](../../../code/frame/odd_enc_q59.py)), closed arithmetically with zero SAT calls.
   - **SAT leaves (198,678 DRAT-verified leaves closing the remaining 161,151 canonical roots):** Built with [odd_enc_q59.py](../../../code/frame/odd_enc_q59.py) (2D product AMO, sound `atmost`-only `ITotalizer` base counters, colour-split square profile + forced corner-waste bounds, grouped `d0` branches, and 4-way `(oT[c-a], oS[a+d])` box-diagonal splitting on square frames):
     - `colour-q59` (**129,235** leaves): colour-specific `ITotalizer` perimeter waste budgets and colour-split square profile.
     - `frame-q59` (**69,440** leaves): plain optimised frame encoding without colour-specific waste totalizers (zero-short-side-waste non-square cases).
     - `colour-q59-diagrep` (**3** leaves): `colour-q59` plus sound diagonal-repeat bounds (`c(line) <= 1 + d_L` and at most `d_L` lines with `>= 2` queens, [odd_diag_repeats.py](../../../code/frame/odd_diag_repeats.py)), closing the `d11` branches of `(0,6,0,6,0,0,1,1)`, `(0,7,0,7,0,0,1,1)` and `(0,8,0,8,0,0,1,1)` directly in 4.7–8.7 s each.
   - Maximum cube depth in the selected minimal partition is **`dL5`** (`156,620` at `L0`; `9,216` at `L1`; `256` at `L2`; `14,952` at `dL0`; `13,625` at `dL1`; `3,147` at `dL2`; `575` at `dL3`; `271` at `dL4`; `16` at `dL5`).

## Run from a clean checkout

Use Python 3.11 or later, the `zstd` executable, and a C/C++ build toolchain. From the repository root, install the Python dependency and build the pinned CaDiCaL and drat-trim versions:

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~15 s)

Verifies the independent 31-queen placement, runs both independent orthodox moment checkers, reconstructs all 849,031 admissible cases and 189,775 survivors, verifies all 17,104 arithmetic colour exclusions, checks every one of the 11,520 symmetry references, and validates all 161,151 exact hybrid cube partitions:

```sh
.venv/bin/python code/frame/replay_q59_archive.py data/frame/q59_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

To rebuild a single frame's CNF, verify its SHA-256 against the index, generate a fresh DRAT proof with CaDiCaL, and verify it with `drat-trim`:

```sh
.venv/bin/python code/frame/replay_q59_archive.py data/frame/q59_release/proof-index.jsonl.zst \
  --regenerate --case 0,4,2,5,0,3,0,0
```

Selecting a non-canonical case automatically resolves and replays its canonical representative. To replay a single leaf cube of a split representative (including box-diagonal cubes `d00`..`d11` and deeper `d11...` cubes), add `--cube <cube>`, e.g.:

```sh
.venv/bin/python code/frame/replay_q59_archive.py data/frame/q59_release/proof-index.jsonl.zst \
  --regenerate --case 0,8,0,8,0,0,1,1 --cube d11
```

### Full SAT replay (~22 h on 8 cores, ~15 h on 12 cores)

Rebuilds all 198,678 leaf CNFs, checks every SHA-256 digest against the index, runs CaDiCaL, and independently verifies each fresh DRAT proof with `drat-trim` before discarding it. Repeat the exact command to resume from `--record`:

```sh
.venv/bin/python code/frame/replay_q59_archive.py data/frame/q59_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q59-replay.jsonl
```

Recorded compute for the 198,678 selected SAT leaves is **118.35 CPU-hours** solving and **60.45 CPU-hours** checking (**178.81 CPU-hours** total; 477.53 GB of uncompressed DRAT proofs verified and discarded). The index is ordered by deficit vector so workers keep their `base_atmost_itot` caches warm.

## Release metadata and soundness checks

- [release-summary.json](release-summary.json) records the SHA-256 digests of `proof-index.jsonl.zst`, the witness, and every encoder/tool source file, together with full census, rule, depth, and timing counts.
- [test_odd_enc_q59.py](../../../code/frame/test_odd_enc_q59.py) checks `_waste_conds` bit-for-bit against `enc.case_extra`, positive soundness on 187 dominating sets ($Q_5, Q_7, Q_9$, and Neuhaus's $Q_{43}$), and performs a complete DRAT-verified refutation of all 2,702 canonical cases of $Q_{15}$ (including cross-checking all 175 arithmetically excluded cases via SAT+DRAT).
- [check_q59_closeout.py](../../../code/frame/check_q59_closeout.py) audits the original Modal + closeout ledgers under `build/q59-frame-modal/` and produced [q59_closeout.json](../q59_closeout.json).
