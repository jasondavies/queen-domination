# Verify the domination number of the 51 × 51 board

The release certifies **γ(Q₅₁) = i(Q₅₁) = 27**. It checks an explicit independent 27-queen dominating set and gives a computer-assisted exclusion of every 26-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 9.8 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q51_independent_27.json](../q51_independent_27.json) gives a centrally symmetric independent dominating set of 27 queens (27 distinct rows, columns, difference diagonals and sum diagonals covering all 2,601 squares).
2. **Global orthodox exclusion.** Every orthodox 26-queen placement on $Q_{51}$ (occupying all 26 even lines or all 25 odd lines on each axis) falls into one of six exhaustive profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`). Two separately written diagonal-moment enumerators ([odd_orthodox_moments.py](../../../code/frame/odd_orthodox_moments.py) branching on omitted differences, and [check_q51_orthodox_independent.py](../../../code/frame/check_q51_orthodox_independent.py) via closure unions from omitted sums) both find **0** compatible moment keys in ~0.5 s. Every remaining 26-queen cover is therefore non-orthodox and has colour split $12+14$ or $13+13$ ($z_0 \in \{12, 13, 14\}$).
3. **Geometric census and whole-root symmetry.** Starting from the 497,201 admissible cases on canonical frame rectangles, Proposition 2.1 excludes 369,337 and the distinct-missing-diagonal / corner-capacity refinement ([odd_census.py](../../../code/frame/odd_census.py)) excludes a further 12,048 (381,385 total), leaving 115,816 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 7,914 cases to **107,902** canonical representatives.
4. **SAT refutations.** All 107,902 representatives are closed by **135,652** DRAT-verified SAT leaves across only two uniform encodings in [odd_enc_opt.py](../../../code/frame/odd_enc_opt.py) (2D product AMO, SBP, square profile, and non-orthodox colour split):
   - `colour-opt` (**62,402** leaves): generalized `ITotalizer` colour-specific perimeter waste budgets (used on square frames and positive-shorter-side-waste non-square frames, plus all Pass-2 retries/splits).
   - `frame-opt` (**73,250** leaves): plain optimized frame encoding without colour-specific waste totalizers.
   - Maximum cube depth is **5** (`106,516` at depth 0; `21,850` at depth 1; `5,102` at depth 2; `1,801` at depth 3; `367` at depth 4; `16` at depth 5).

## Run from a clean checkout

Use Python 3.11 or later, the `zstd` executable, and a C/C++ build toolchain. From the repository root, install the Python dependency and build the pinned CaDiCaL and drat-trim versions:

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~10 s)

Verifies the independent 27-queen placement, runs both independent orthodox moment checkers, reconstructs all 497,201 admissible cases and 115,816 survivors, checks every one of the 7,914 symmetry references, and checks all 107,902 exact binary-cube partitions:

```sh
.venv/bin/python code/frame/replay_q51_archive.py data/frame/q51_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

To rebuild a single frame's CNF, verify its SHA-256 against the index, generate a fresh DRAT proof with CaDiCaL, and verify it with `drat-trim`:

```sh
.venv/bin/python code/frame/replay_q51_archive.py data/frame/q51_release/proof-index.jsonl.zst \
  --regenerate --case 0,21,1,2,2,0,1,1
```

Selecting a non-canonical case automatically resolves and replays its canonical representative. To replay a single leaf cube of a split representative, add `--cube <bits>`.

### Full SAT replay (~16 h on 8 cores, ~11 h on 12 cores)

Rebuilds all 135,652 leaf CNFs, checks every SHA-256 digest against the index, runs CaDiCaL, and independently verifies each fresh DRAT proof with `drat-trim` before discarding it. Repeat the exact command to resume from `--record`:

```sh
.venv/bin/python code/frame/replay_q51_archive.py data/frame/q51_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q51-replay.jsonl
```

Recorded compute for the 135,652 selected leaves is **97.92 CPU-hours** solving and **32.88 CPU-hours** checking (**130.80 CPU-hours** total; 397.7 GB of uncompressed DRAT proofs verified and discarded). The index is ordered by deficit vector so workers keep their `Base` formula caches warm.

## Release metadata and soundness checks

- [release-summary.json](release-summary.json) records the SHA-256 digests of `proof-index.jsonl.zst`, the witness, and every encoder/tool source file, together with full census, rule, depth, and timing counts.
- [test_odd_enc_opt.py](../../../code/frame/test_odd_enc_opt.py) checks positive soundness of `excluded_tight` and `odd_enc_opt` on 187 dominating sets ($Q_5, Q_7, Q_9$, and Neuhaus's $Q_{43}$) and performs a complete DRAT-verified refutation of all 2,702 canonical cases of $Q_{15}$.
- [check_q51_closeout.py](../../../code/frame/check_q51_closeout.py) audits the original local run ledgers under `build/q51-local/` and produced [q51_closeout.json](../q51_closeout.json).
