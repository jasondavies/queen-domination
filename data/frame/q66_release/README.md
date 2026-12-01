# Verify the domination number of the 66 × 66 board

The release certifies **γ(Q₆₆) = i(Q₆₆) = 34**. It checks an explicit monochromatic independent 34-queen dominating set and gives a computer-assisted exclusion of every 33-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 913 KB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q66_independent_34.json](../q66_independent_34.json) gives a monochromatic independent dominating set of 34 queens (33 independent off-diagonal queens on `{0,2,...,64}²` plus the corner `(65,65)`, occupying 34 distinct rows, columns, difference diagonals and sum diagonals covering all 4,356 squares).
2. **Geometric census and whole-root symmetry.** Starting from the 151,793 admissible 8-tuples on canonical frame rectangles (`even_census.all_admissible_even(66)`), the distinct-missing-diagonal / corner-capacity filter (`excluded_even` in [even_census.py](../../../code/frame/even_census.py)) excludes 122,210 (80.5%), leaving 29,583 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 171 cases to **29,412** canonical representatives.
3. **Arithmetic colour-parity exclusions (`arith-colour-even`, 17,265 roots).** Without any orthodox assumption, exact colour-specific perimeter waste balance (`is_even_arith_excluded` in [even_enc_opt.py](../../../code/frame/even_enc_opt.py)) has zero feasible splits for **17,265** canonical representatives (including all non-square frames with odd maximum span on $n = 4m+2$, which force $2z_0 = 33$), closing them purely arithmetically with zero SAT calls.
4. **Odd-line monochromatic diagonal-moment exclusion.** For $Q_{66}$ ($k = 33$ odd), any 33-queen cover occupying all 33 odd rows and all 33 odd columns ($\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 65\}$ — the exact shape of Weakley's 15-queen cover of $Q_{30}$) must satisfy exact 1st and 2nd integer diagonal-moment identities with at most two remainder diagonals beyond the forced $0 \bmod 4$ and $2 \bmod 4$ intervals. Two independent enumerators ([even_monochromatic_moments.py](../../../code/frame/even_monochromatic_moments.py) and `check_odd_line_moments_independent` in [check_q66_closeout.py](../../../code/frame/check_q66_closeout.py)) both find **0** compatible moment keys for $Q_{66}$ (while recovering Weakley's unique $Q_{30}$ key and matching direct SAT on $Q_6\text{–}Q_{26}$).
5. **DRAT-verified SAT refutations (12,162 leaves closing the remaining 12,147 canonical roots).** Built with [even_enc_opt.py](../../../code/frame/even_enc_opt.py) (2D product AMO, sound `atmost`-only `ITotalizer` base counters, colour-specific `ITotalizer` waste budgets, colour-split square profile + forced corner-waste bounds, and grouped `d0` branches):
   - `frame-even` (**10,068** leaves): plain optimised even-board frame encoding (non-square cases).
   - `colour-even` (**2,089** leaves): colour-specific waste budgets and colour-split square profile (square frames).
   - `colour-even-no-odd-perm` (**5** leaves): `colour-even` plus the single 66-literal clause forbidding $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 65\}$ ([even_monochromatic_moments.py](../../../code/frame/even_monochromatic_moments.py)), closing the `d11` branches of `(0,1,0,1,0,0,dT,dS)` ($d_T + d_S \le 2$) in 0.08–3.13 s each.
   - Maximum cube depth in the selected minimal partition is **`dL0`** (`12,142` at `L0`, `20` at `dL0`).

## Run from a clean checkout

Use Python 3.11 or later, the `zstd` executable, and a C/C++ build toolchain. From the repository root, install the Python dependency and build the pinned CaDiCaL and drat-trim versions:

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~2 s)

Verifies the independent 34-queen placement, runs both independent odd-line monochromatic moment checkers, reconstructs all 151,793 admissible cases and 29,583 survivors, verifies all 17,265 arithmetic colour exclusions, checks every one of the 171 symmetry references, and validates all 12,147 exact hybrid cube partitions:

```sh
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

To rebuild a single frame's CNF, verify its SHA-256 against the index, generate a fresh DRAT proof with CaDiCaL, and verify it with `drat-trim`:

```sh
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst \
  --regenerate --case 6,7,6,7,0,0,0,0
```

To replay one of the five `colour-even-no-odd-perm` `d11` leaves:

```sh
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst \
  --regenerate --case 0,1,0,1,0,0,0,0 --cube d11
```

### Full SAT replay (~20 min on 8 cores, ~13 min on 12 cores)

Rebuilds all 12,162 leaf CNFs, checks every SHA-256 digest against the index, runs CaDiCaL, and independently verifies each fresh DRAT proof with `drat-trim` before discarding it. Repeat the exact command to resume from `--record`:

```sh
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q66-replay.jsonl
```

Recorded compute for the 12,162 selected SAT leaves is **1.65 CPU-hours** solving and **0.89 CPU-hours** checking (**2.54 CPU-hours** total; 7.17 GB of uncompressed DRAT proofs verified and discarded). The index is ordered by deficit vector so workers keep their `base_atmost_itot` caches warm.

## Release metadata and soundness checks

- [release-summary.json](release-summary.json) records the SHA-256 digests of `proof-index.jsonl.zst`, the witness, and every encoder/tool source file, together with full census, rule, depth, and timing counts.
- [test_even_enc_opt.py](../../../code/frame/test_even_enc_opt.py) verifies soundness on 25 positive even covers ($Q_4, Q_6, Q_{10}$, and Weakley's monochromatic 15-queen cover of $Q_{30}$) and performs complete DRAT-verified refutations of $Q_{14}$ and $Q_{16}$ (cross-checking all 129 arithmetically excluded $Q_{14}$ cases via plain SAT+DRAT).
- [check_q66_closeout.py](../../../code/frame/check_q66_closeout.py) audits the original local + closeout ledgers under `build/q66-local/` and produced [q66_closeout.json](../q66_closeout.json).
