# Verify the domination number of the 74 × 74 board

The release certifies **γ(Q₇₄) = i(Q₇₄) = 38**. It checks an explicit independent 38-queen dominating set and gives a computer-assisted exclusion of every 37-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 1.37 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q74_independent_38.json](../q74_independent_38.json) gives a monochromatic independent 38-queen dominating set (37 off-diagonal queens on `{0,2,...,72}²` plus the corner `(73,73)`, covering all 5,476 squares with all 38 queens pairwise non-attacking).
2. **Geometric census and whole-root symmetry.** Starting from the 232,199 admissible 8-tuples on canonical frame rectangles (`even_census.all_admissible_even(74)`), the distinct-missing-diagonal / corner-capacity filter (`excluded_even` in [even_census.py](../../../code/frame/even_census.py)) excludes 187,679 (80.8%), leaving 44,520 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 210 cases to **44,310** canonical representatives.
3. **Pure-arithmetic colour-waste exclusion (`arith-colour-even`, 26,015 roots).** Because $74 \equiv 2 \pmod 4$, every non-square frame whose required even- or odd-colour deficit exceeds the colour-split waste budget is closed arithmetically (`is_even_arith_excluded` in [even_enc_opt.py](../../../code/frame/even_enc_opt.py)), eliminating 58.7% of all canonical representatives before any SAT solver runs.
4. **Odd-line monochromatic diagonal-moment exclusion.** For $Q_{74}$ ($k = 37$), both independent enumerators in [even_oddline_moments.py](../../../code/frame/even_oddline_moments.py) (`verify_odd_line_excluded_even` and `verify_odd_line_excluded_bruteforce`) find **0** compatible moment keys for $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 73\}$.
5. **DRAT-verified SAT refutations (18,310 leaves closing the remaining 18,295 canonical roots).** Built with [even_enc_opt.py](../../../code/frame/even_enc_opt.py):
   - `frame-even` (**15,480** leaves): plain optimised even-board frame encoding (non-square cases).
   - `colour-even` (**2,825** leaves): colour-specific waste budgets and colour-split square profile (square frames).
   - `colour-even-no-odd-perm` (**5** leaves): `colour-even` plus the single 74-literal clause forbidding $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 73\}$ ([even_oddline_moments.py](../../../code/frame/even_oddline_moments.py)), closing the `d11` branches of `(0,1,0,1,0,0,dT,dS)` ($(d_T, d_S) \in \{(0,0), (1,0), (0,1), (2,0), (0,2)\}$) in 0.13–3.98 s each.
   - Maximum cube depth in the selected minimal partition is **`dL0`** (`18,290` at `L0`, `20` at `dL0`).

## Run from a clean checkout

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~2 s)

```sh
.venv/bin/python code/frame/replay_q74_archive.py data/frame/q74_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

```sh
.venv/bin/python code/frame/replay_q74_archive.py data/frame/q74_release/proof-index.jsonl.zst \
  --regenerate --case 0,1,0,1,0,0,0,0 --cube d11
```

### Full SAT replay (~40 min on 8 cores, ~25 min on 12 cores)

```sh
.venv/bin/python code/frame/replay_q74_archive.py data/frame/q74_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q74-replay.jsonl
```

Recorded compute for the 18,310 selected SAT leaves is **3.51 CPU-hours** solving and **1.67 CPU-hours** checking (**5.18 CPU-hours** total; 13.75 GB of uncompressed DRAT proofs verified and discarded).
