# Verify the domination number of the 63 × 63 board

The release certifies **γ(Q₆₃) = i(Q₆₃) = 33**. It checks an explicit independent 33-queen dominating set and gives a computer-assisted exclusion of every 32-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 17.3 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q63_independent_33.json](../q63_independent_33.json) gives a centrally symmetric, monochromatic independent dominating set of 33 queens (32 queens forming a permutation of the even lines `{0,2,...,62}²` plus the center `(31,31)`, occupying 33 distinct rows, columns, difference diagonals and sum diagonals covering all 3,969 squares).
2. **Global orthodox exclusion.** Every orthodox 32-queen placement on $Q_{63}$ (occupying all 32 even lines or all 31 odd lines on each axis) falls into one of six exhaustive profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`). Two separately written diagonal-moment enumerators ([odd_orthodox_moments.py](../../../code/frame/odd_orthodox_moments.py) branching on omitted differences, and [check_q51_orthodox_independent.py](../../../code/frame/check_q51_orthodox_independent.py) via closure unions from omitted sums) both find **0** compatible moment keys in ~1.2–2.3 s. Every remaining 32-queen cover is therefore non-orthodox and has colour split $15+17$ or $16+16$ ($z_0 \in \{15, 16, 17\}$).
3. **Geometric census and whole-root symmetry.** Starting from the 1,082,432 admissible cases on canonical frame rectangles, Proposition 2.1 excludes 823,954 and the distinct-missing-diagonal / corner-capacity refinement ([odd_census.py](../../../code/frame/odd_census.py)) excludes a further 20,607 (844,561 total), leaving 237,871 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 13,690 cases to **224,181** canonical representatives.
4. **Arithmetic exclusions and SAT refutations.**
   - **`arith-colour-q59` (21,828 roots):** Non-square `d4` cases whose colour-specific perimeter waste balance has zero feasible splits (`is_colour_arith_excluded` in [odd_enc_q59.py](../../../code/frame/odd_enc_q59.py)), closed arithmetically with zero SAT calls.
   - **SAT leaves (249,102 DRAT-verified leaves closing the remaining 202,353 canonical roots):** Built with [odd_enc_q59.py](../../../code/frame/odd_enc_q59.py) (2D product AMO, sound `atmost`-only `ITotalizer` base counters, colour-split square profile + forced corner-waste bounds, grouped `d0` branches, and 4-way `(oT[c-a], oS[a+d])` box-diagonal splitting on square frames):
     - `colour-q59` (**161,105** leaves): colour-specific `ITotalizer` perimeter waste budgets and colour-split square profile.
     - `frame-q59` (**87,992** leaves): plain optimised frame encoding without colour-specific waste totalizers (zero-short-side-waste non-square cases).
     - `colour-q59-diagrep` (**5** leaves): `colour-q59` plus sound diagonal-repeat bounds (`c(line) <= 1 + d_L` and at most `d_L` lines with `>= 2` queens, [odd_diag_repeats.py](../../../code/frame/odd_diag_repeats.py)), closing the `d11` branches of `(0,m,0,m,0,0,1,1)` for $m \in \{5, 6, 7, 8, 9\}$ directly in 10.8–25.9 s each.
   - Maximum cube depth in the selected minimal partition is **`dL5`** (`197,005` at `L0`; `11,393` at `L1`; `752` at `L2`; `17,557` at `dL0`; `15,275` at `dL1`; `5,122` at `dL2`; `1,209` at `dL3`; `613` at `dL4`; `176` at `dL5`).

## Run from a clean checkout

Use Python 3.11 or later, the `zstd` executable, and a C/C++ build toolchain. From the repository root, install the Python dependency and build the pinned CaDiCaL and drat-trim versions:

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~20 s)

Verifies the independent 33-queen placement, runs both independent orthodox moment checkers, reconstructs all 1,082,432 admissible cases and 237,871 survivors, verifies all 21,828 arithmetic colour exclusions, checks every one of the 13,690 symmetry references, and validates all 202,353 exact hybrid cube partitions:

```sh
.venv/bin/python code/frame/replay_q63_archive.py data/frame/q63_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

To rebuild a single frame's CNF, verify its SHA-256 against the index, generate a fresh DRAT proof with CaDiCaL, and verify it with `drat-trim`:

```sh
.venv/bin/python code/frame/replay_q63_archive.py data/frame/q63_release/proof-index.jsonl.zst \
  --regenerate --case 0,4,2,5,0,3,0,0
```

Selecting a non-canonical case automatically resolves and replays its canonical representative. To replay a single leaf cube of a split representative (including box-diagonal cubes `d00`..`d11` and deeper `d11...` cubes), add `--cube <cube>`, e.g.:

```sh
.venv/bin/python code/frame/replay_q63_archive.py data/frame/q63_release/proof-index.jsonl.zst \
  --regenerate --case 0,8,0,8,0,0,1,1 --cube d11
```

### Full SAT replay (~30 h on 8 cores, ~20 h on 12 cores)

Rebuilds all 249,102 leaf CNFs, checks every SHA-256 digest against the index, runs CaDiCaL, and independently verifies each fresh DRAT proof with `drat-trim` before discarding it. Repeat the exact command to resume from `--record`:

```sh
.venv/bin/python code/frame/replay_q63_archive.py data/frame/q63_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q63-replay.jsonl
```

Recorded compute for the 249,102 selected SAT leaves is **160.33 CPU-hours** solving and **78.13 CPU-hours** checking (**238.46 CPU-hours** total; 636.36 GB of uncompressed DRAT proofs verified and discarded). The index is ordered by deficit vector so workers keep their `base_atmost_itot` caches warm.

## Release metadata and soundness checks

- [release-summary.json](release-summary.json) records the SHA-256 digests of `proof-index.jsonl.zst`, the witness, and every encoder/tool source file, together with full census, rule, depth, and timing counts.
- [test_odd_enc_q59.py](../../../code/frame/test_odd_enc_q59.py) checks `_waste_conds` bit-for-bit against `enc.case_extra`, positive soundness on 187 dominating sets ($Q_5, Q_7, Q_9$, and Neuhaus's $Q_{43}$), and performs a complete DRAT-verified refutation of all 2,702 canonical cases of $Q_{15}$ (including SAT+DRAT cross-checking of all 175 arithmetically excluded cases).
- [check_q63_closeout.py](../../../code/frame/check_q63_closeout.py) audits the original Modal + closeout ledgers under `build/q63-frame-modal/` and produced [q63_closeout.json](../q63_closeout.json).
