# Verify the domination number of the 70 × 70 board

The release certifies **γ(Q₇₀) = i(Q₇₀) = 36**. It checks an explicit independent 36-queen dominating set and gives a computer-assisted exclusion of every 35-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 1.13 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q70_independent_36.json](../q70_independent_36.json) gives a monochromatic independent 36-queen dominating set (35 off-diagonal queens on `{0,2,...,68}²` plus the corner `(69,69)`, covering all 4,900 squares with all 36 queens pairwise non-attacking).
2. **Geometric census and whole-root symmetry.** Starting from the 188,802 admissible 8-tuples on canonical frame rectangles (`even_census.all_admissible_even(70)`), the distinct-missing-diagonal / corner-capacity filter (`excluded_even` in [even_census.py](../../../code/frame/even_census.py)) excludes 152,322 (80.7%), leaving 36,480 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 190 cases to **36,290** canonical representatives.
3. **Pure-arithmetic colour-waste exclusion (`arith-colour-even`, 21,255 roots).** Because $70 \equiv 2 \pmod 4$, every non-square frame whose required even- or odd-colour deficit exceeds the colour-split waste budget is closed arithmetically (`is_even_arith_excluded` in [even_enc_opt.py](../../../code/frame/even_enc_opt.py)), eliminating 58.6% of all canonical representatives before any SAT solver runs.
4. **Odd-line monochromatic diagonal-moment exclusion.** For $Q_{70}$ ($k = 35$), any 35-queen cover occupying all 35 odd rows and all 35 odd columns ($\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 69\}$) must satisfy exact 1st and 2nd integer diagonal-moment identities with at most two remainder diagonals beyond the forced $0 \bmod 4$ and $2 \bmod 4$ intervals. Both independent enumerators in [even_oddline_moments.py](../../../code/frame/even_oddline_moments.py) (`verify_odd_line_excluded_even` and `verify_odd_line_excluded_bruteforce`) find **0** compatible moment keys for $Q_{70}$.
5. **DRAT-verified SAT refutations (15,050 leaves closing the remaining 15,035 canonical roots).** Built with [even_enc_opt.py](../../../code/frame/even_enc_opt.py):
   - `frame-even` (**12,540** leaves): plain optimised even-board frame encoding (non-square cases).
   - `colour-even` (**2,505** leaves): colour-specific waste budgets and colour-split square profile (square frames).
   - `colour-even-no-odd-perm` (**5** leaves): `colour-even` plus the single 70-literal clause forbidding $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 69\}$ ([even_oddline_moments.py](../../../code/frame/even_oddline_moments.py)), closing the `d11` branches of `(0,1,0,1,0,0,dT,dS)` ($(d_T, d_S) \in \{(0,0), (1,0), (0,1), (2,0), (0,2)\}$) in 0.10–3.55 s each.
   - Maximum cube depth in the selected minimal partition is **`dL0`** (`15,030` at `L0`, `20` at `dL0`).

## Run from a clean checkout

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~2 s)

```sh
.venv/bin/python code/frame/replay_q70_archive.py data/frame/q70_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

```sh
.venv/bin/python code/frame/replay_q70_archive.py data/frame/q70_release/proof-index.jsonl.zst \
  --regenerate --case 0,1,0,1,0,0,0,0 --cube d11
```

### Full SAT replay (~25 min on 8 cores, ~16 min on 12 cores)

```sh
.venv/bin/python code/frame/replay_q70_archive.py data/frame/q70_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q70-replay.jsonl
```

Recorded compute for the 15,050 selected SAT leaves is **2.00 CPU-hours** solving and **1.06 CPU-hours** checking (**3.07 CPU-hours** total; 10.03 GB of uncompressed DRAT proofs verified and discarded).
