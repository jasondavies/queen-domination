# Verify the domination number of the 67 × 67 board

The release certifies **γ(Q₆₇) = i(Q₆₇) = 35**. It checks an explicit independent 35-queen dominating set and gives a computer-assisted exclusion of every 34-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 23.31 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q67_independent_35.json](../q67_independent_35.json) gives a centrally symmetric, monochromatic independent dominating set of 35 queens (34 queens forming a permutation of the even lines `{0,2,...,66}²` plus the center `(33,33)`, occupying 35 distinct rows, columns, difference diagonals and sum diagonals covering all 4,489 squares).
2. **Global orthodox exclusion.** Every orthodox 34-queen placement on $Q_{67}$ (occupying all 34 even lines or all 33 odd lines on each axis) falls into one of six exhaustive profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`). Two separately written diagonal-moment enumerators ([odd_orthodox_moments.py](../../../code/frame/odd_orthodox_moments.py) and [check_q51_orthodox_independent.py](../../../code/frame/check_q51_orthodox_independent.py)) find **0** hits across all five non-`EE` profiles and exactly **2** mirror-symmetric `EE` moment candidates (`(dt=1, ds=3, radii=(28,7))` and `(dt=3, ds=1, radii=(6,27))`). In [q67_orthodox_exclusion.py](../../../code/frame/q67_orthodox_exclusion.py), splitting the 34 queens by the parity of `a - b` fixes the 6 odd-difference queens (`d ∈ {-5,-3,-1,1,3,5}`, `s ∈ {-4,-2,0,0,2,4}`) to two transpose index sets, leaving 14 even-even queens whose sum diagonals satisfy `a + b - 33 ≡ 3 (mod 4)` with exact sum `-16`, contradicting the required sum `-30` of the 14 `3 mod 4` entries in `S_ms`. Every remaining 34-queen cover is therefore non-orthodox and has colour split `16+18` or `17+17` ($z_0 \in \{16, 17, 18\}$).
3. **Geometric census and whole-root symmetry.** Starting from the 1,360,917 admissible cases on canonical frame rectangles, Proposition 2.1 excludes 1,042,233 and the distinct-missing-diagonal / corner-capacity refinement ([odd_census.py](../../../code/frame/odd_census.py)) excludes a further 24,156 (1,066,389 total), leaving 294,528 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 16,081 cases to **278,447** canonical representatives.
4. **Arithmetic exclusions and SAT refutations.**
   - **`arith-colour-q59` (27,291 roots):** Non-square `d4` cases whose colour-specific perimeter waste balance has zero feasible splits (`is_colour_arith_excluded` in [odd_enc_q59.py](../../../code/frame/odd_enc_q59.py)), closed arithmetically with zero SAT calls.
   - **SAT leaves (320,651 DRAT-verified leaves closing the remaining 251,156 canonical roots):** Built with [odd_enc_q59.py](../../../code/frame/odd_enc_q59.py) (2D product AMO, sound `atmost`-only `ITotalizer` base counters, colour-split square profile + forced corner-waste bounds, grouped `d0` branches, and 4-way `(oT[c-a], oS[a+d])` box-diagonal splitting on square frames):
     - `colour-q59` (**210,573** leaves): colour-specific `ITotalizer` perimeter waste budgets and colour-split square profile.
     - `frame-q59` (**110,068** leaves): plain optimised frame encoding without colour-specific waste totalizers (zero-short-side-waste non-square cases).
     - `colour-q59-diagrep` (**10** leaves): `colour-q59` plus sound diagonal-repeat bounds (`c(line) <= 1 + d_L` and at most `d_L` lines with `>= 2` queens, [odd_diag_repeats.py](../../../code/frame/odd_diag_repeats.py)), closing the `d11` branches of `(0,5,0,5,0,0,0,1)`, `(0,5,1,4,0,0,0,2)`, and `(0,m,0,m,0,0,1,1)` for $m \in \{1,4,5,6,7,8,9,10\}$.
   - Maximum cube depth in the selected minimal partition is **`dL6`** (`244,757` at `L0`; `16,199` at `L1`; `1,678` at `L2`; `32` at `L3`; `20,146` at `dL0`; `21,320` at `dL1`; `10,430` at `dL2`; `2,958` at `dL3`; `2,296` at `dL4`; `627` at `dL5`; `208` at `dL6`).

## Run from a clean checkout

Use Python 3.11 or later, the `zstd` executable, and a C/C++ build toolchain. From the repository root, install the Python dependency and build the pinned CaDiCaL and drat-trim versions:

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~25 s)

Verifies the independent 35-queen placement, runs the dual orthodox exclusion + EE parity-split proof, reconstructs all 1,360,917 admissible cases and 294,528 survivors, verifies all 27,291 arithmetic colour exclusions, checks every one of the 16,081 symmetry references, and validates all 251,156 exact hybrid cube partitions:

```sh
.venv/bin/python code/frame/replay_q67_archive.py data/frame/q67_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

To rebuild a single frame's CNF, verify its SHA-256 against the index, generate a fresh DRAT proof with CaDiCaL, and verify it with `drat-trim`:

```sh
.venv/bin/python code/frame/replay_q67_archive.py data/frame/q67_release/proof-index.jsonl.zst \
  --regenerate --case 0,8,0,8,0,0,1,1 --cube d11
```

### Full SAT replay (~48 h on 8 cores, ~32 h on 12 cores)

Rebuilds all 320,651 leaf CNFs, checks every SHA-256 digest against the index, runs CaDiCaL, and independently verifies each fresh DRAT proof with `drat-trim` before discarding it. Repeat the exact command to resume from `--record`:

```sh
.venv/bin/python code/frame/replay_q67_archive.py data/frame/q67_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q67-replay.jsonl
```

Recorded compute for the 320,651 selected SAT leaves is **257.61 CPU-hours** solving and **121.20 CPU-hours** checking (**378.82 CPU-hours** total; 947.41 GB of uncompressed DRAT proofs verified and discarded). The index is ordered by deficit vector so workers keep their `base_atmost_itot` caches warm.

## Release metadata and soundness checks

- [release-summary.json](release-summary.json) records the SHA-256 digests of `proof-index.jsonl.zst`, the witness, and every encoder/tool source file, together with full census, rule, depth, and timing counts.
- [q67_orthodox_exclusion.py](../../../code/frame/q67_orthodox_exclusion.py) proves 0 orthodox 34-queen covers on $Q_{67}$ in ~5.3 s using both independent diagonal-moment enumerators plus the exact `EE` parity-split sum contradiction (`-16 != -30`).
- [check_q67_closeout.py](../../../code/frame/check_q67_closeout.py) audits the original Modal + closeout ledgers under `build/q67-frame-modal/` and produced [q67_closeout.json](../q67_closeout.json).
