# Verify the domination number of the 72 × 72 board

The release certifies **γ(Q₇₂) = i(Q₇₂) = 37**. It checks an explicit independent 37-queen dominating set and gives a computer-assisted exclusion of every 36-queen placement. A reviewer can regenerate and check every SAT proof from a clean Git checkout using the 2.93 MB portable proof index (`proof-index.jsonl.zst`).

## Proof structure

1. **Upper bound.** [q72_independent_37.json](../q72_independent_37.json) gives a monochromatic independent 37-queen dominating set (36 off-diagonal queens on `{0,2,...,70}²` plus the corner `(71,71)`, covering all 5,184 squares with all 37 queens pairwise non-attacking).
2. **Geometric census and whole-root symmetry.** Starting from the 209,931 admissible 8-tuples on canonical frame rectangles (`even_census.all_admissible_even(72)`), the distinct-missing-diagonal / corner-capacity filter (`excluded_even` in [even_census.py](../../../code/frame/even_census.py)) excludes 169,404 (80.7%), leaving 40,527 surviving cases. Identifying full 8-parameter cases under the eight board symmetries maps 210 cases to **40,317** canonical representatives.
3. **Odd-line monochromatic diagonal-moment exclusion.** For $Q_{72}$ ($k = 36$), both independent enumerators in [even_oddline_moments.py](../../../code/frame/even_oddline_moments.py) (`verify_odd_line_excluded_even` and `verify_odd_line_excluded_bruteforce`) find **0** compatible moment keys for $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 71\}$.
4. **DRAT-verified SAT refutations (40,329 leaves closing all 40,317 canonical roots).** Built with [even_enc_opt.py](../../../code/frame/even_enc_opt.py):
   - `frame-even` (**36,900** leaves): plain optimised even-board frame encoding (non-square cases).
   - `colour-even` (**3,425** leaves): colour-specific waste budgets and colour-split square profile (square frames).
   - `colour-even-no-odd-perm` (**4** leaves): `colour-even` plus the single 72-literal clause forbidding $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 71\}$ ([even_oddline_moments.py](../../../code/frame/even_oddline_moments.py)), closing the `d11` branches of `(0,1,0,1,0,0,dT,dS)` ($d_T, d_S \in \{0, 1\}$) in 0.14–5.12 s each.
   - Maximum cube depth in the selected minimal partition is **`dL0`** (`40,313` at `L0`, `16` at `dL0`).

## Run from a clean checkout

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Quick check (~2 s)

```sh
.venv/bin/python code/frame/replay_q72_archive.py data/frame/q72_release/proof-index.jsonl.zst --index-only
```

### Targeted SAT replay

```sh
.venv/bin/python code/frame/replay_q72_archive.py data/frame/q72_release/proof-index.jsonl.zst \
  --regenerate --case 0,1,0,1,0,0,1,1 --cube d11
```

### Full SAT replay (~75 min on 8 cores, ~50 min on 12 cores)

```sh
.venv/bin/python code/frame/replay_q72_archive.py data/frame/q72_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q72-replay.jsonl
```

Recorded compute for the 40,329 selected SAT leaves is **6.46 CPU-hours** solving and **3.33 CPU-hours** checking (**9.79 CPU-hours** total; 25.77 GB of uncompressed DRAT proofs verified and discarded).
