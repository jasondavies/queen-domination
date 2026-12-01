# Verify the domination number of the 68 × 68 board

The release certifies **γ(Q₆₈) = 35**. It checks an explicit 35-queen dominating set and gives a computer-assisted exclusion of every 34-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 2.39 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q68_35.json](../q68_35.json) gives a monochromatic 35-queen dominating set (34 off-diagonal queens on `{0,2,...,66}²` plus the corner `(67,67)`, covering all 4,624 squares).
2. **Geometric census and whole-root symmetry.** Starting from the 169,785 admissible 8-tuples on canonical frame rectangles (`even_census.all_admissible_even(68)`), the distinct-missing-diagonal / corner-capacity filter (`excluded_even` in [even_census.py](../../../code/frame/even_census.py)) excludes 136,728 (80.5%), leaving 33,057 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 190 cases to **32,867** canonical representatives.
3. **Odd-line monochromatic diagonal-moment exclusion.** For $Q_{68}$ ($k = 34$), any 34-queen cover occupying all 34 odd rows and all 34 odd columns ($\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 67\}$) must satisfy exact 1st and 2nd integer diagonal-moment identities with at most two remainder diagonals beyond the forced $0 \bmod 4$ and $2 \bmod 4$ intervals. Both independent enumerators in [even_oddline_moments.py](../../../code/frame/even_oddline_moments.py) (`verify_odd_line_excluded_even` and `verify_odd_line_excluded_bruteforce`) find **0** compatible moment keys for $Q_{68}$.
4. **DRAT-verified SAT refutations (32,879 leaves closing all 32,867 canonical roots).** Built with [even_enc_opt.py](../../../code/frame/even_enc_opt.py) (2D product AMO, sound `atmost`-only `ITotalizer` base counters, colour-specific `ITotalizer` waste budgets, colour-split square profile + forced corner-waste bounds, and grouped `d0` branches):
   - `frame-even` (**29,925** leaves): plain optimised even-board frame encoding (non-square cases).
   - `colour-even` (**2,950** leaves): colour-specific waste budgets and colour-split square profile (square frames).
   - `colour-even-no-odd-perm` (**4** leaves): `colour-even` plus the single 68-literal clause forbidding $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 67\}$ ([even_oddline_moments.py](../../../code/frame/even_oddline_moments.py)), closing the `d11` branches of `(0,1,0,1,0,0,dT,dS)` ($d_T, d_S \in \{0, 1\}$) in 0.20–6.56 s each.
   - Maximum cube depth in the selected minimal partition is **`dL0`** (`32,863` at `L0`, `16` at `dL0`).

## Run from a clean checkout

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~2 s)

```sh
.venv/bin/python code/frame/replay_q68_archive.py data/frame/q68_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

```sh
.venv/bin/python code/frame/replay_q68_archive.py data/frame/q68_release/proof-index.jsonl.zst \
  --regenerate --case 0,1,0,1,0,0,1,1 --cube d11
```

### Full SAT replay (~45 min on 8 cores, ~30 min on 12 cores)

```sh
.venv/bin/python code/frame/replay_q68_archive.py data/frame/q68_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q68-replay.jsonl
```

Recorded compute for the 32,879 selected SAT leaves is **3.80 CPU-hours** solving and **2.18 CPU-hours** checking (**5.97 CPU-hours** total; 18.96 GB of uncompressed DRAT proofs verified and discarded).
