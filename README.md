# γ(Q₃₅) = 19, γ(Q₄₇) = 25, γ(Q₅₁) = 27, γ(Q₅₉) = 31, γ(Q₆₃) = 33, γ(Q₆₆) = 34 and queen domination numbers up to n = 66

This repository accompanies two papers and follow-up computations for Q₅₁, Q₅₉, Q₆₃ and Q₆₆. The
[first paper](paper/queen-domination.pdf) develops the frame method, proves γ(Q₃₅) = 19, and certifies
values through n = 46. The [follow-up](paper/q47-domination.pdf) extends the method to prove
γ(Q₄₇) = 25. Building on those reductions, optimised frame pipelines certify γ(Q₅₁) = i(Q₅₁) = 27,
γ(Q₅₉) = i(Q₅₉) = 31, γ(Q₆₃) = i(Q₆₃) = 33, and γ(Q₆₆) = i(Q₆₆) = 34. Each result has its own
standalone verifier.

## γ(Q₆₆) = i(Q₆₆) = 34 (1 December 2026)

Thirty-three queens cannot occupy or attack every square of a 66 × 66 board, while 34 pairwise
nonattacking queens can.

- **Upper bound.** A monochromatic independent 34-queen placement (33 independent off-diagonal queens
  on `{0,2,…,64}²` plus the corner `(65,65)`) occupies 34 distinct rows, columns, difference diagonals
  and sum diagonals, and dominates all 4,356 squares, giving γ(Q₆₆) ≤ i(Q₆₆) ≤ 34. The verifier
  [replay_q66_archive.py](code/frame/replay_q66_archive.py) checks the placement directly.
  [Independent 34-queen placement](data/frame/q66_independent_34.json)
- **Lower bound.**
  1. *Tightened even census and whole-root symmetry.* Of the 151,793 admissible 8-tuples on canonical
     frame rectangles, the distinct-missing-diagonal / corner-capacity refinement
     ([even_census.py](code/frame/even_census.py)) excludes 122,210 (80.5%), leaving 29,583
     survivors. Full 8-parameter symmetry maps 171 cases to **29,412** canonical representatives.
  2. *Arithmetic colour-parity exclusions.* Without any orthodox assumption, exact colour-specific
     perimeter waste balance (`is_even_arith_excluded` in [even_enc_opt.py](code/frame/even_enc_opt.py))
     eliminates **17,265** canonical representatives purely arithmetically with zero SAT calls
     (including every non-square frame with odd maximum span on $n = 4m+2$, which forces $2z_0 = 33$),
     leaving **12,147** SAT roots.
  3. *Odd-line monochromatic moment exclusion.* Any 33-queen cover occupying all 33 odd rows and all
     33 odd columns ($\mathrm{oR} = \mathrm{oC} = \{1,3,\dots,65\}$, the exact shape of Weakley’s
     15-queen cover of Q₃₀) must satisfy exact integer 1st and 2nd diagonal-moment identities with at
     most two remainder diagonals. Both independent moment enumerators
     ([even_monochromatic_moments.py](code/frame/even_monochromatic_moments.py) and
     [check_q66_closeout.py](code/frame/check_q66_closeout.py)) find zero compatible moment keys for
     Q₆₆ (while recovering Weakley’s unique Q₃₀ key and matching direct SAT on Q₆–Q₂₆).
  4. *DRAT-verified SAT refutations.* All **12,147** SAT roots are closed by **12,162** DRAT-verified
     UNSAT leaves (12,142 at `L0`, 20 at `dL0`; maximum cube depth `dL0`) using sound `atmost`-only
     `ITotalizer` base counters, colour-specific waste budgets, colour-split square profile + forced
     corner-waste bounds, and the single 66-literal odd-line exclusion clause on the five
     `(0,1,0,1,0,0,dT,dS)` `d11` leaves ($d_T + d_S \le 2$). Recorded compute for the selected leaves
     is **1.65 CPU-hours** solving and **0.89 CPU-hours** checking (**2.54 CPU-hours** total; 7.17 GB
     of uncompressed DRAT proofs verified and discarded), completed entirely on a single local machine.
- **Context.** Combined with Q₆₃ and earlier results, this determines γ(Q_n) for every **n ≤ 66**.
  The smallest open board is now **n = 67**.

### Verify the Q₆₆ result

Install the dependencies and pinned tools following the [Q₆₆ verification guide](data/frame/q66_release/README.md).
From the repository root, this quick check (~2 s) verifies the independent 34-queen placement, runs
both independent odd-line monochromatic moment checkers, reconstructs all 151,793 admissible cases and
29,583 survivors, verifies all 17,265 arithmetic colour exclusions, and checks all 171 symmetry
references and 12,147 exact hybrid cube partitions:

```sh
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst --index-only
```

Full verification rebuilds all 12,162 SAT leaf CNFs, checks every SHA-256 digest against the index,
generates fresh DRAT proofs with CaDiCaL, and verifies each proof with drat-trim (~20 min on eight
cores; rerun with the same `--record` path to resume):

```sh
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst --regenerate --workers 8 \
  --record build/q66-replay.jsonl
```

### What the Q₆₆ proof relies on

The 913 KB portable index records 17,265 arithmetic exclusions and 12,162 DRAT-verified SAT leaves:

| Index rule | Count | How the branch is closed |
| --- | ---: | --- |
| `arith-colour-even` | 17,265 roots | Colour-specific perimeter waste balance has zero feasible splits (checked directly in Python; zero SAT calls). |
| `frame-even` | 10,068 leaves | Product-AMO + `atmost`-only `ITotalizer` even-board frame formula (non-square cases). |
| `colour-even` | 2,089 leaves | `frame-even` plus colour-specific `ITotalizer` perimeter waste budgets, colour-split square profile, and forced corner-waste bounds (square frames). |
| `colour-even-no-odd-perm` | 5 leaves | `colour-even` plus the single 66-literal clause forbidding $\mathrm{oR} = \mathrm{oC} = \{1,3,\dots,65\}$ ([even_monochromatic_moments.py](code/frame/even_monochromatic_moments.py)), closing the `d11` branches of `(0,1,0,1,0,0,dT,dS)` ($d_T + d_S \le 2$). |

### Files for the Q₆₆ result

- The [Q₆₆ release directory](data/frame/q66_release/) contains the 913 KB portable proof index
  ([proof-index.jsonl.zst](data/frame/q66_release/proof-index.jsonl.zst)),
  [release-summary.json](data/frame/q66_release/release-summary.json), and replay instructions.
- [even_census.py](code/frame/even_census.py), [even_enc_opt.py](code/frame/even_enc_opt.py),
  [even_monochromatic_moments.py](code/frame/even_monochromatic_moments.py),
  [test_even_enc_opt.py](code/frame/test_even_enc_opt.py), [even_batch.py](code/frame/even_batch.py),
  [check_q66_closeout.py](code/frame/check_q66_closeout.py),
  [build_q66_release.py](code/frame/build_q66_release.py), and
  [replay_q66_archive.py](code/frame/replay_q66_archive.py) implement enumeration, optimised encoding,
  moment exclusion, soundness testing, solving, closeout auditing
  ([q66_closeout.json](data/frame/q66_closeout.json)), release packaging, and clean-checkout replay.

## γ(Q₆₃) = i(Q₆₃) = 33 (1 December 2026)

Thirty-two queens cannot occupy or attack every square of a 63 × 63 board, while 33 pairwise
nonattacking queens can.

- **Upper bound.** A centrally symmetric, monochromatic independent 33-queen placement (32 queens
  forming a permutation of the even lines `{0,2,…,62}²` plus the center `(31,31)`) occupies 33
  distinct rows, columns, difference diagonals and sum diagonals, and dominates all 3,969 squares,
  giving γ(Q₆₃) ≤ i(Q₆₃) ≤ 33. The verifier [replay_q63_archive.py](code/frame/replay_q63_archive.py)
  checks the placement directly. [Independent 33-queen placement](data/frame/q63_independent_33.json)
- **Lower bound.**
  1. *Global orthodox exclusion.* Every orthodox 32-queen cover falls into one of six exhaustive
     profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`). Both independent diagonal-moment
     enumerators ([odd_orthodox_moments.py](code/frame/odd_orthodox_moments.py) and
     [check_q51_orthodox_independent.py](code/frame/check_q51_orthodox_independent.py)) find zero
     compatible moment keys in ~1.2–2.3 s. Every remaining 32-queen cover is therefore nonorthodox
     and has colour split 15 + 17 or 16 + 16.
  2. *Tightened census and whole-root symmetry.* Of the 1,082,432 admissible cases on canonical frame
     rectangles, Proposition 2.1 excludes 823,954 and the distinct-missing-diagonal / corner-capacity
     refinement ([odd_census.py](code/frame/odd_census.py)) excludes a further 20,607 (844,561 total),
     leaving 237,871 survivors. Full 8-parameter symmetry maps 13,690 cases to **224,181** canonical
     representatives.
  3. *Arithmetic exclusions and SAT refutations.* Of the 224,181 representatives, **21,828**
     non-square `d4` cases have empty colour-perimeter split sets (`is_colour_arith_excluded` in
     [odd_enc_q59.py](code/frame/odd_enc_q59.py)) and close purely arithmetically with zero SAT calls.
     The remaining **202,353** representatives are closed by **249,102** DRAT-verified SAT leaves
     (maximum cube depth `dL5`) using sound `atmost`-only `ITotalizer` base counters, colour-split
     square profile + forced corner-waste bounds, collapsed `d0` branches, 4-way box-diagonal
     splitting on square frames, and diagonal-repeat bounds ([odd_diag_repeats.py](code/frame/odd_diag_repeats.py))
     on five `(0,m,0,m,0,0,1,1)` roots ($m \in \{5,6,7,8,9\}$). Recorded compute for the selected
     leaves is **160.33 CPU-hours** solving and **78.13 CPU-hours** checking (**238.46 CPU-hours**
     total; 277.24 CPU-hours including timeouts)—25% less CPU than Q₄₇ despite 2.28× more canonical
     roots.
- **Context.** Combined with Q₄₇, Q₅₁, Q₅₉, Đukić’s γ(Q₄₈) = 25, Östergård and Weakley’s odd values,
  Neuhaus’s odd constructions, and E. Chan’s even boards through Q₆₄, this determines γ(Q_n) for
  every **n ≤ 65** (with **n = 66** subsequently resolved above).

### Verify the Q₆₃ result

Install the dependencies and pinned tools following the [Q₆₃ verification guide](data/frame/q63_release/README.md).
From the repository root, this quick check (~20 s) verifies the independent 33-queen placement, runs
both independent orthodox moment checkers, reconstructs the 1,082,432-case census and 237,871
survivors, verifies all 21,828 arithmetic colour exclusions, and checks all 13,690 symmetry
references and 202,353 exact hybrid cube partitions:

```sh
.venv/bin/python code/frame/replay_q63_archive.py data/frame/q63_release/proof-index.jsonl.zst --index-only
```

Full verification rebuilds all 249,102 SAT leaf CNFs, checks every SHA-256 digest against the index,
generates fresh DRAT proofs with CaDiCaL, and verifies each proof with drat-trim (~30 hours on eight
cores; rerun with the same `--record` path to resume):

```sh
.venv/bin/python code/frame/replay_q63_archive.py data/frame/q63_release/proof-index.jsonl.zst --regenerate --workers 8 \
  --record build/q63-replay.jsonl
```

### What the Q₆₃ proof relies on

The 17.3 MB portable index records 21,828 arithmetic exclusions and 249,102 DRAT-verified SAT leaves:

| Index rule | Count | How the branch is closed |
| --- | ---: | --- |
| `arith-colour-q59` | 21,828 roots | Colour-specific perimeter waste balance has zero feasible splits (checked directly in Python; zero SAT calls). |
| `colour-q59` | 161,105 leaves | Product-AMO + `atmost`-only `ITotalizer` base, generalised `ITotalizer` colour-specific perimeter waste budgets, colour-split square profile + forced corner-waste bounds, and nonorthodox colour split (`z₀ ∈ {15, 16, 17}`). |
| `frame-q59` | 87,992 leaves | Product-AMO + `atmost`-only `ITotalizer` frame formula without colour-specific waste totalizers (zero-short-side-waste non-square cases). |
| `colour-q59-diagrep` | 5 leaves | `colour-q59` plus sound diagonal-repeat bounds (`c(line) <= 1 + d_L` and at most `d_L` repeated lines), closing the `d11` branches of `(0,m,0,m,0,0,1,1)` for $m \in \{5,6,7,8,9\}$. |

The Q₆₃ proof uses the exact same pinned encoders ([odd_enc_q59.py](code/frame/odd_enc_q59.py) and
[odd_diag_repeats.py](code/frame/odd_diag_repeats.py)) validated by
[test_odd_enc_q59.py](code/frame/test_odd_enc_q59.py).

### Files for the Q₆₃ result

- The [Q₆₃ release directory](data/frame/q63_release/) contains the 17.3 MB portable proof index
  ([proof-index.jsonl.zst](data/frame/q63_release/proof-index.jsonl.zst)),
  [release-summary.json](data/frame/q63_release/release-summary.json), and replay instructions.
- [modal_q63_frame.py](code/modal_q63_frame.py), [check_q63_closeout.py](code/frame/check_q63_closeout.py),
  [build_q63_release.py](code/frame/build_q63_release.py), and
  [replay_q63_archive.py](code/frame/replay_q63_archive.py) implement solving, closeout auditing
  ([q63_closeout.json](data/frame/q63_closeout.json)), release packaging, and clean-checkout replay.

## γ(Q₅₉) = i(Q₅₉) = 31 (30 November 2026)

Thirty queens cannot occupy or attack every square of a 59 × 59 board, while 31 pairwise
nonattacking queens can.

- **Upper bound.** A centrally symmetric, monochromatic, interior-only (`[1..57]²`) independent
  31-queen placement occupies 31 distinct rows, columns, difference diagonals and sum diagonals, and
  dominates all 3,481 squares, giving γ(Q₅₉) ≤ i(Q₅₉) ≤ 31. The verifier
  [replay_q59_archive.py](code/frame/replay_q59_archive.py) checks the placement directly.
  [Independent 31-queen placement](data/frame/q59_independent_31.json)
- **Lower bound.**
  1. *Global orthodox exclusion.* Every orthodox 30-queen cover falls into one of six exhaustive
     profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`). Both independent diagonal-moment
     enumerators ([odd_orthodox_moments.py](code/frame/odd_orthodox_moments.py) and
     [check_q51_orthodox_independent.py](code/frame/check_q51_orthodox_independent.py)) find zero
     compatible moment keys in ~1–1.7 s. Every remaining 30-queen cover is therefore nonorthodox and
     has colour split 14 + 16 or 15 + 15.
  2. *Tightened census and whole-root symmetry.* Of the 849,031 admissible cases on canonical frame
     rectangles, Proposition 2.1 excludes 641,849 and the distinct-missing-diagonal / corner-capacity
     refinement ([odd_census.py](code/frame/odd_census.py)) excludes a further 17,407 (659,256 total),
     leaving 189,775 survivors. Full 8-parameter symmetry maps 11,520 cases to **178,255** canonical
     representatives.
  3. *Arithmetic exclusions and SAT refutations.* Of the 178,255 representatives, **17,104**
     non-square `d4` cases have empty colour-perimeter split sets (`is_colour_arith_excluded` in
     [odd_enc_q59.py](code/frame/odd_enc_q59.py)) and close purely arithmetically with zero SAT calls.
     The remaining **161,151** representatives are closed by **198,678** DRAT-verified SAT leaves
     (maximum cube depth `dL5`) using sound `atmost`-only `ITotalizer` base counters, colour-split
     square profile + forced corner-waste bounds, collapsed `d0` branches, 4-way box-diagonal
     splitting on square frames, and diagonal-repeat bounds ([odd_diag_repeats.py](code/frame/odd_diag_repeats.py))
     on three `(0,m,0,m,0,0,1,1)` roots. Recorded compute for the selected leaves is **118.35 CPU-hours**
     solving and **60.45 CPU-hours** checking (**178.81 CPU-hours** total; 206.24 CPU-hours including
     timeouts)—44% less CPU than Q₄₇ despite 82% more canonical roots.
- **Context.** Combined with Q₄₇, Q₅₁, Đukić’s γ(Q₄₈) = 25, Östergård and Weakley’s odd values,
  Neuhaus’s odd constructions, and E. Chan’s even boards through Q₆₄, this determined γ(Q_n) for
  every **n ≤ 62** (with **n = 63** subsequently resolved above).

### Verify the Q₅₉ result

Install the dependencies and pinned tools following the [Q₅₉ verification guide](data/frame/q59_release/README.md).
From the repository root, this quick check (~15 s) verifies the independent 31-queen placement, runs
both independent orthodox moment checkers, reconstructs the 849,031-case census and 189,775 survivors,
verifies all 17,104 arithmetic colour exclusions, and checks all 11,520 symmetry references and
161,151 exact hybrid cube partitions:

```sh
.venv/bin/python code/frame/replay_q59_archive.py data/frame/q59_release/proof-index.jsonl.zst --index-only
```

Full verification rebuilds all 198,678 SAT leaf CNFs, checks every SHA-256 digest against the index,
generates fresh DRAT proofs with CaDiCaL, and verifies each proof with drat-trim (~22 hours on eight
cores; rerun with the same `--record` path to resume):

```sh
.venv/bin/python code/frame/replay_q59_archive.py data/frame/q59_release/proof-index.jsonl.zst --regenerate --workers 8 \
  --record build/q59-replay.jsonl
```

### What the Q₅₉ proof relies on

The 13.8 MB portable index records 17,104 arithmetic exclusions and 198,678 DRAT-verified SAT leaves:

| Index rule | Count | How the branch is closed |
| --- | ---: | --- |
| `arith-colour-q59` | 17,104 roots | Colour-specific perimeter waste balance has zero feasible splits (checked directly in Python; zero SAT calls). |
| `colour-q59` | 129,235 leaves | Product-AMO + `atmost`-only `ITotalizer` base, generalised `ITotalizer` colour-specific perimeter waste budgets, colour-split square profile + forced corner-waste bounds, and nonorthodox colour split (`z₀ ∈ {14, 15, 16}`). |
| `frame-q59` | 69,440 leaves | Product-AMO + `atmost`-only `ITotalizer` frame formula without colour-specific waste totalizers (zero-short-side-waste non-square cases). |
| `colour-q59-diagrep` | 3 leaves | `colour-q59` plus sound diagonal-repeat bounds (`c(line) <= 1 + d_L` and at most `d_L` repeated lines), closing the `d11` branches of `(0,6,0,6)`, `(0,7,0,7)`, `(0,8,0,8)` with `dT = dS = 1`. |

Soundness of [odd_enc_q59.py](code/frame/odd_enc_q59.py) and [odd_diag_repeats.py](code/frame/odd_diag_repeats.py)
is checked by [test_odd_enc_q59.py](code/frame/test_odd_enc_q59.py) against 187 positive dominating
sets (Q₅, Q₇, Q₉ and Neuhaus’s Q₄₃) and a complete DRAT-verified refutation of all 2,702 canonical
cases of Q₁₅ (including SAT+DRAT cross-checking of all 175 arithmetically excluded cases).

### Files for the Q₅₉ result

- The [Q₅₉ release directory](data/frame/q59_release/) contains the 13.8 MB portable proof index
  ([proof-index.jsonl.zst](data/frame/q59_release/proof-index.jsonl.zst)),
  [release-summary.json](data/frame/q59_release/release-summary.json), and replay instructions.
- [odd_enc_q59.py](code/frame/odd_enc_q59.py) and [odd_diag_repeats.py](code/frame/odd_diag_repeats.py)
  implement the Q₅₉ SAT encoder, colour-split square profile, arithmetic colour-split filter, and
  diagonal-repeat bounds; [test_odd_enc_q59.py](code/frame/test_odd_enc_q59.py) validates soundness.
- [q59_batch.py](code/frame/q59_batch.py), [q59_closeout.py](code/frame/q59_closeout.py),
  [modal_q59_frame.py](code/modal_q59_frame.py), [check_q59_closeout.py](code/frame/check_q59_closeout.py),
  [build_q59_release.py](code/frame/build_q59_release.py), and
  [replay_q59_archive.py](code/frame/replay_q59_archive.py) implement solving, closeout auditing
  ([q59_closeout.json](data/frame/q59_closeout.json)), release packaging, and clean-checkout replay.

## γ(Q₅₁) = i(Q₅₁) = 27 (30 November 2026)

Twenty-six queens cannot occupy or attack every square of a 51 × 51 board, while 27 pairwise
nonattacking queens can.

- **Upper bound.** A centrally symmetric independent 27-queen placement occupies 27 distinct rows,
  columns, difference diagonals and sum diagonals, and dominates all 2,601 squares, giving
  γ(Q₅₁) ≤ i(Q₅₁) ≤ 27. The verifier [replay_q51_archive.py](code/frame/replay_q51_archive.py) checks
  the placement directly. [Independent 27-queen placement](data/frame/q51_independent_27.json)
- **Lower bound.**
  1. *Global orthodox exclusion.* Every orthodox 26-queen cover (occupying all 26 even lines or all 25
     odd lines on each axis) falls into one of six exhaustive profiles (`EE`, `EO_0`, `EO_1`, `OO_0`,
     `OO_1`, `OO_2`). Two separately written diagonal-moment enumerators—branching on omitted
     differences ([odd_orthodox_moments.py](code/frame/odd_orthodox_moments.py)) and closure unions
     from omitted sums ([check_q51_orthodox_independent.py](code/frame/check_q51_orthodox_independent.py))—both
     find zero compatible moment keys in ~0.5 s. Every remaining 26-queen cover is therefore
     nonorthodox and has colour split 12 + 14 or 13 + 13.
  2. *Tightened census and whole-root symmetry.* Of the 497,201 admissible cases on canonical frame
     rectangles, Proposition 2.1 excludes 369,337 and the distinct-missing-diagonal / corner-capacity
     refinement ([odd_census.py](code/frame/odd_census.py)) excludes a further 12,048 (381,385 total),
     leaving 115,816 survivors. Full 8-parameter symmetry maps 7,914 cases to **107,902** canonical
     representatives.
  3. *SAT refutations.* All 107,902 representatives are closed by **135,652** DRAT-verified SAT leaves
     (maximum cube depth 5) using 2D product at-most-one encoding and generalised colour-specific
     perimeter budgets across square and non-square frames ([odd_enc_opt.py](code/frame/odd_enc_opt.py)).
     Recorded compute for the selected leaves is **97.92 CPU-hours** solving and **32.88 CPU-hours**
     checking (**130.80 CPU-hours** total; 153.51 CPU-hours including Pass-1 timeouts)—less than half
     the SAT cost of Q₄₇ despite the larger board.
- **Context.** Combined with Q₄₇, Đukić’s γ(Q₄₈) = 25, Östergård and Weakley’s odd values, and
  E. Chan’s even boards through Q₆₄, this determined γ(Q_n) for every n ≤ 58 (with n = 59 subsequently
  resolved above).

### Verify the Q₅₁ result

Install the dependencies and pinned tools following the [Q₅₁ verification guide](data/frame/q51_release/README.md).
From the repository root, this quick check (~7 s) verifies the independent 27-queen placement, runs
both independent orthodox moment checkers, reconstructs the 497,201-case census and 115,816 survivors,
and checks all 7,914 symmetry references and 107,902 binary-cube partitions:

```sh
.venv/bin/python code/frame/replay_q51_archive.py data/frame/q51_release/proof-index.jsonl.zst --index-only
```

Full verification rebuilds all 135,652 leaf CNFs, checks every SHA-256 digest against the index,
generates fresh DRAT proofs with CaDiCaL, and verifies each proof with drat-trim (~16 hours on eight
cores; rerun with the same `--record` path to resume):

```sh
.venv/bin/python code/frame/replay_q51_archive.py data/frame/q51_release/proof-index.jsonl.zst --regenerate --workers 8 \
  --record build/q51-replay.jsonl
```

### What the Q₅₁ proof relies on

The 135,652 leaves in the 9.8 MB portable index use only two uniform SAT encodings (no legacy rules,
reused core bundles, or per-branch arithmetic patches):

| Index rule | Leaves | How the branch is closed |
| --- | ---: | --- |
| `colour-opt` | 62,402 | Product-AMO frame formula with generalised `ITotalizer` colour-specific perimeter waste budgets and nonorthodox colour bounds (`z₀ ∈ {12, 13, 14}`). |
| `frame-opt` | 73,250 | Product-AMO frame formula without colour-specific waste totalizers (used on zero-short-side-waste high-deficit cases). |

Soundness of the tightened margin bound and optimised encoder is checked by
[test_odd_enc_opt.py](code/frame/test_odd_enc_opt.py) against 187 positive dominating sets (Q₅, Q₇,
Q₉ and Neuhaus’s Q₄₃) and a complete DRAT-verified refutation of all 2,702 canonical cases of Q₁₅.
Both orthodox moment checkers are validated on Q₇ through Q₅₁ (correctly returning hits on every
order with γ(Q_n) = (n+1)/2, including Neuhaus’s Q₄₃, and zero hits on Q₁₅, Q₃₅, Q₄₇ and Q₅₁).

### Files for the Q₅₁ result

- The [Q₅₁ release directory](data/frame/q51_release/) contains the 9.8 MB portable proof index
  ([proof-index.jsonl.zst](data/frame/q51_release/proof-index.jsonl.zst)),
  [release-summary.json](data/frame/q51_release/release-summary.json), and replay instructions.
- [odd_orthodox_moments.py](code/frame/odd_orthodox_moments.py) and
  [check_q51_orthodox_independent.py](code/frame/check_q51_orthodox_independent.py) implement the two
  independent global orthodox exclusions.
- [odd_census.py](code/frame/odd_census.py) implements the canonical 8-tuple census and tightened
  missing-diagonal / corner-capacity filter; [odd_enc_opt.py](code/frame/odd_enc_opt.py) implements the
  product-AMO and generalised colour-perimeter encoder.
- [q51_batch.py](code/frame/q51_batch.py), [q51_closeout.py](code/frame/q51_closeout.py),
  [check_q51_closeout.py](code/frame/check_q51_closeout.py), and
  [replay_q51_archive.py](code/frame/replay_q51_archive.py) implement solving, closeout auditing
  ([q51_closeout.json](data/frame/q51_closeout.json)), and clean-checkout replay.

## γ(Q₄₇) = i(Q₄₇) = 25 (27 November 2026)

Twenty-four queens cannot occupy or attack every square of a 47 × 47 board. Since Östergård and Weakley
(2001), the known bounds had allowed either 24 or 25.
[Hexagon 2611.01246v1](https://hexagonmath.org/2611.01246v1) · [PDF](paper/q47-domination.pdf) ·
[LaTeX source](paper/q47-domination.tex)

- **Upper bound.** In zero-based (column, row) coordinates, a set of 24 queens in the even columns leaves
  exactly one square uncovered, (7, 46). Adding a queen there gives a dominating set of 25. Östergård and
  Weakley’s independent 25-queen placement also gives i(Q₄₇) = 25. The verifier
  [replay_q47_archive.py](code/frame/replay_q47_archive.py) checks both placements.
  [24-queen placement](data/frame/q47_24_one_hole.json) · [Independent placement](data/frame/q47_independent_25.json)
- **Lower bound.** The frame is the rectangle bounded by the outermost empty rows and columns.
  The initial census chooses one rectangle per symmetry class. For each rectangle it lists the
  possible deficits, the differences between 24 and the numbers of occupied rows, columns and diagonals
  of each slope. A margin bound excludes 271,298 of the 369,412 cases. A symmetry preserving a rectangle
  can still exchange its row and column deficits, or its two diagonal deficits. Identifying these
  equivalent cases gives 91,017 representatives for the 98,114 survivors. The six rules in the table
  below close every branch of those representatives.
- **Context.** Đukić established γ(Q₄₈) = 25, Östergård and Weakley gave γ(Q₄₉) = 25, and E. Chan (2026)
  established γ(Q₅₀) = 26 as part of his results for even boards through 64. Together with Q₄₇,
  these give every value through n = 50. As of 27 November 2026, the smallest open case is n = 51.
  [Đukić on Q₄₈](https://doi.org/10.5281/zenodo.24537290) ·
  [Östergård and Weakley](https://doi.org/10.37236/1573) ·
  [Chan on even boards from 50 through 64](https://hexagonmath.org/pdf/2611.01169v1)

### Verify the Q₄₇ result

Install the dependencies and pinned tools following the [verification guide](data/frame/q47_release/README.md).
From the repository root, this quick check verifies both placements, counts the 98,114 surviving cases,
and checks the symmetry references and branch partitions.

```sh
.venv/bin/python code/frame/replay_q47_archive.py data/frame/q47_release/proof-index.jsonl.zst --index-only
```

An intermediate check replays all 3,402 core and arithmetic leaves in 166 representatives.
The release guide documents `--certificates-only` and includes its recorded result.

Full verification also checks the arithmetic exclusions and core certificates, and regenerates and checks
the SAT proofs. Component timings suggest about 35 hours on eight fully occupied cores. Scratch space
depends on the proofs being checked concurrently. Set `TMPDIR` to select a scratch disk. Rerun the
command with the same local record to resume.

```sh
.venv/bin/python code/frame/replay_q47_archive.py data/frame/q47_release/proof-index.jsonl.zst --regenerate --workers 8 \
  --record build/q47-replay.jsonl
```

### What the Q₄₇ proof relies on

The paper proves the geometric exclusions and the conditions for each branch rule. The verifier
checks the placements, reconstructs the surviving cases, and checks that the branches partition each
representative. The 131,547 leaves in the published index have six rule labels.

| Index rule | Leaves | How the branch is closed |
| --- | ---: | --- |
| `frame` | 126,101 | Refute the ordinary frame SAT formula under the branch assumptions. |
| `colour` | 1,982 | Add separate perimeter bounds for the two square colours before refuting the formula. |
| `legacy` | 62 | The stored proof uses the historical `run_hard.py` formula with symmetry breaking. |
| `core` | 3,203 | Reuse 1,527 DRAT certificates. Each refutes a subset of the root clauses and the unit clauses fixing branch choices. The certificate applies to any branch of that root that makes the required choices. |
| `axis` | 182 | Enumerate occupied row and column counts by parity. Exclude the branch if no queen distribution survives or every survivor has an excluded profile. |
| `mixed-moments` | 17 | Force a queen at the intersection of the exceptional even row and column, then rule out the remaining diagonal ranks by their sums and sums of squares. |

The table records the stored encodings. In fresh replay, the 128,145 SAT leaves use 122,250 ordinary
formulas and 5,895 colour-strengthened formulas. Each proof is checked by drat-trim against a formula
whose digest the verifier checks. The mathematical conclusion also depends on the frame census being
complete, the encoders representing every possible placement, and the arithmetic enumerations covering
every allowed profile. The Q₄₇ case list, odd-board margin bound and new branch reductions lie outside
the Lean formalisation. Their justification is in the paper and their executable checks are in Python.
For odd boards with k = (n+1)/2 queens, the earlier frame encoder’s validation suite had one board
already known to admit no cover at that count, n = 15 with eight queens. Q₄₇ with 24 queens is in
the same regime.

An *orthodox* placement occupies all rows of one parity and all columns of one parity.
For the shared orthodox certificate, the 563-byte DRAT trace checks the formula produced by the
diagonal enumerator. The enumerator supplies the reason each candidate can be eliminated. A separately
written checker enumerates the diagonal choices directly from the grid and checks the same exclusion.
[Independent orthodox check](code/frame/check_q47_orthodox_enumeration.py)

**Historical audit.** The last 15 branches of the original search, in 13 frames, were closed by
diagonal moment identities. In the published index, five of those branches belong to roots covered by
symmetry. Of the other ten, four use the even-permutation exclusion, two the odd-repeat exclusion, and
four the mixed-moment rule. The original closeout audit requires untracked working files under
`build/` (run ledgers and branch archives), so a Git clone alone cannot reproduce that audit.
The five-second first pass closed 87,116 cases and timed out on 10,998.
Some early runs discarded their raw traces after a successful DRAT check and retained only the
verification receipt. Fresh replay generates and checks new proofs from the committed release files.

### Files for the Q₄₇ paper

- The [release directory](data/frame/q47_release/) contains the proof index, the core certificates,
  replacement formula hashes and replay instructions.
- The [margin bound](code/frame/odd_margin_bounds.py) supplies the geometric filter. The
  [colour encoder](code/frame/odd_colour_perimeter.py) adds perimeter bounds to square-frame formulas.
- The [axis checker](code/frame/check_q47_axis_reduction.py) checks parity propagation and invokes
  the relevant profile exclusion. The [terminal moment code](code/frame/q47_terminal_moments.py)
  implements the diagonal tests.
- The [terminal certificates](data/frame/q47_terminal_moments/) and
  [same-parity certificates](data/frame/q47_same_parity/) preserve the original arithmetic evidence.
  A [separate enumeration](code/frame/check_q47_terminal_enumeration.py) checks all 15 original
  terminal branches without a SAT solver.

## γ(Q₃₅) = i(Q₃₅) = 19 and certified values through n = 46

The first paper proves that eighteen queens cannot occupy or attack every square of a 35 × 35
board, and nineteen can.
[Hexagon 2611.00830v1](https://hexagonmath.org/2611.00830v1) · [PDF](paper/queen-domination.pdf) ·
[LaTeX source](paper/queen-domination.tex) · [OEIS A075458](https://oeis.org/A075458)

Östergård and Weakley (2001) had narrowed γ(Q₃₅) to 18 or 19. Their independent 19-queen set also
gives i(Q₃₅) = 19 once the lower bound is proved. Corollary 1.2 of the first paper shows that 35
is the smallest odd n > 15 with γ(Q_n) = ⌈n/2⌉ + 1.

The lower bound is computer-assisted:
- A dominating set is split by the box of its outermost empty rows and columns (the *frame*) and by the
  deficits of occupied lines.
- Exact counting identities for the border and the sides of the box make each of the 128,941 cases a
  small SAT problem.
- Every case is refuted by CaDiCaL with a DRAT proof checked by drat-trim.

The reduction and the completeness of the case list are formalised in Lean 4 (`lean/`), modulo the CNF
encoding and the SAT certificates. A separately written second encoding, solved with Kissat and without
symmetry breaking, independently refutes the 585 hardest cases and a sample of 2,200 others.

The same method, with DRAT proofs, gives **γ(Q₄₀) = 21, γ(Q₄₂) = 22, γ(Q₄₄) = 23 and γ(Q₄₆) = 24**. These are
the first certified values for these boards. They confirm the claims in S. Neuhaus's 2009 dissertation
(below), which rest on an uncertified integer-programming computation.

The repository also contains **independent confirmations of known even values**:
- The same frame method gives DRAT-checked proofs of γ(Q₃₂) = 17, γ(Q₃₄) = 18 and γ(Q₃₆) = 19, and of
  γ(Q₂₆) = 14 and γ(Q₂₈) = 15.
- For n = 26, 28 there is also a second, completely independent two-stage method: a line relaxation plus
  SAT, with DRAT certificates for both stages and a complete certificate replay.

**Prior work on the even confirmations**

- The October 2026 preprint *Hint and Conquer: New Queen Domination Numbers by SAT Solving* covers even
  boards through n = 38. It first established the values for n = 26, 28, 32, 34 and 36, together with
  γ(Q₃₈) = 20, using DRAT-checked SAT proofs. Its box split with counting hints is the basis of the
  frame method here. [Preprint](https://github.com/TahaRostami/Gamma/blob/hint-and-conquer/doc.pdf)
- They had been claimed earlier, by an integer-programming computation without certificates, in
  S. Neuhaus's dissertation (Universität zu Köln, 2009, [kups.ub.uni-koeln.de/2916](https://kups.ub.uni-koeln.de/2916/)).
- For n = 26, the repository [github.com/jkolantree/BSC](https://github.com/jkolantree/BSC) contains a Lean 4
  development, committed in August 2026, whose final theorem states γ(Q₂₆) = 14. Its proof uses parity
  shadows, polynomial identities and a monochromatic case analysis, not SAT. We have not built or checked it.
- An earlier version of this repository presented γ(Q₂₆) and γ(Q₂₈) as new; that was wrong and has been
  corrected.

For n = 37, 39, 41 and 45, Östergård and Weakley give γ(Q_n) = ⌈n/2⌉. For n = 43,
Neuhaus's explicit 22-set (checked here) and the lower bound ⌈n/2⌉ give γ(Q₄₃) = 22.

### Results of the first paper

- **Theorem 1.1.** γ(Q₃₅) = i(Q₃₅) = 19.
  - **Upper bound.** Two explicit 19-sets, checked by the script. One is ours. The other is the
    independent set of Östergård–Weakley.
  - **Lower bound (paper, Sections 2–3).**
    - The list L(35, 18) has 5,050 canonical frames and 128,941 cases.
    - 128,356 cases are refuted by a plain formula.
    - The remaining 585 zero-deficit cases need residual symmetry breaking (Lemma 2.5). Of these, 508 are
      refuted whole and 77 by verified 16-way cube covers (1,755 cubes).
    - Every proof was checked by drat-trim, and there is no satisfiable case.
    - The run took 53.1 + 27.6 CPU hours (solve + check), and the proofs came to about 232 GB.
    - All 130,111 formulas were rebuilt and their SHA-256 hashes compared with the records.
- **Theorem 1.3** (claimed by Neuhaus). γ(Q₄₀) = 21, γ(Q₄₂) = 22, γ(Q₄₄) = 23, γ(Q₄₆) = 24.
  - The frame method gives 24,871, 29,447, 34,854 and 40,728 cases, all UNSAT with drat-trim-verified
    proofs.
  - No case timed out at 1,800 s, so neither symmetry breaking nor cubes were used.
  - The case lists were also rebuilt by a separate enumeration with a Burnside check of the frame counts
    (`code/frame/final_check40.py`).
  - Upper-bound sets:
    - for Q₄₀, Q₄₂ and Q₄₆, found by SAT search and checked;
    - for Q₄₄, Neuhaus's 22-set of Q₄₃ plus a corner (file from
      [github.com/stefanneuhaus/queens-domination-solutions](https://github.com/stefanneuhaus/queens-domination-solutions),
      CC BY 4.0, included unchanged in `data/frame/neuhaus/`).
- **Theorem 1.4** (Hint and Conquer; claimed by Neuhaus). γ(Q₂₆) = 14, γ(Q₂₈) = 15, γ(Q₃₂) = 17,
  γ(Q₃₄) = 18, γ(Q₃₆) = 19.
  - The frame method has records for all five, every case UNSAT and DRAT-verified, plus the explicit
    upper-bound sets.
  - For n = 26, 28 the line-relaxation method is a second proof (below).
- **Lean (paper, Section 7).** `lean/` formalises the reduction (Layer 1) for general n and k ≤ n − 2:
  - the identities (F), (V), (H);
  - the covering Proposition 2.3;
  - the semantic part of Lemma 2.4 (soundness of the formulas) and Lemma 2.5 (residual symmetry);
  - that the enumerated case list equals the lists of the n = 32 and n = 35 runs (343 kernel computations);
  - the 19-queen upper bound.

  Its final theorem `gamma_35_eq_19_of_cases35_unsat_mixed` derives γ(Q₃₅) = 19 from the hypothesis that
  every listed case has no model (plain, or with the symmetry-breaking condition). **Not formalised:**
  - Layer 2: that the CNF written by `code/frame/enc.py` (and the symmetry-breaking clauses and cubes)
    has a model whenever `CaseSat` does;
  - the DRAT certificates;
  - the link between the Lean data file and the records. A script checks that link (the `leandata`
    step).

  Axioms: only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` and no `native_decide`.
- **Cross-check for n = 35 (paper, Section 6).** This is a second case enumeration and a second encoding
  (`code/xcheck35/`): sorting networks, the product at-most-one encoding, and the identities as
  equalities for every box shape. It is solved with Kissat 4.0.4 without any symmetry breaking.
  - Its controls are finished:
    - k = (n−1)/2 for every odd n ≤ 35;
    - complete runs of (13, 7) and (15, 8);
    - zero-deficit differential tests against the main encoder.
  - **The 585 hard cases:** all refuted. 14 needed cube splitting, giving 795 UNSAT leaves; the run took
    76.5 CPU hours.
  - **A sample of 2,200 other cases** (2,000 random and the 200 slowest in the main run): all UNSAT.
  - There is no SAT formula and no disagreement with the main computation.
  - The script rebuilds all 809 + 2,200 formulas and compares their hashes.
- **Line relaxation for n = 26, 28 (paper, Section 8).** Take a dominating set D of n/2 queens, with z_q
  queens of colour q. Choose n/2 empty rows A and n/2 empty columns B.
  - Every colour-q square of A × B is attacked diagonally, so these squares are covered by at most z_q
    difference diagonals and at most z_q sum diagonals of colour q.
  - Stage 1 enumerates the pairs (A, B) that pass this test, up to the four colour-preserving symmetries:
    10,888 pairs for n = 26 and 118,765 for n = 28.
  - Stage 2 shows that for none of these pairs do n/2 queens outside the rows A and columns B dominate
    the board.
  - Both stages are certified by DRAT proofs checked with drat-trim:
    - stage 2 with one unsatisfiable CNF per pair;
    - stage 1 with a cube-and-conquer refutation of the relaxation with every listed pair excluded.
  - The complete certificate replay (`--certify-all`) has been run. Its records are in `data/replay/`.
  - Second programs, the cloud ledger and the validation are described in the paper (Section 8.4).

### Reproduce the Q₃₅ paper and its results through n = 46

The driver for this paper is `scripts/verify.py`. Q₄₇ has a
[separate verifier](data/frame/q47_release/README.md).

You need:
- Python 3.12 with `python-sat==1.9.dev24` (`requirements.txt`). It bundles the CaDiCaL 1.9.5 used for
  the incremental enumerations in `refcheck.py`.
- gcc, `curl`, `sha256sum`, `latexmk`/`pdflatex`.
- CaDiCaL rel-3.1.0 and drat-trim (commit `2e3b2dc`). Neither is included in this repository.
  `scripts/get_tools.sh` downloads both from GitHub, checks their SHA-256 and builds them in `tools/`,
  which is git-ignored. To use local copies of the tarballs, set `CADICAL_TARBALL=…` and
  `DRATTRIM_TARBALL=…`.
- For `--lean` only: elan (it installs Lean 4.35.0 from `lean/lean-toolchain`), network access for
  `lake exe cache get` (prebuilt Mathlib), and about 8 GB of disk in `lean/.lake/` (git-ignored).
- To rerun the cross-check solver calls (not needed by the script): Kissat 4.0.4 (built from git
  `8af8e56f`, SHA-256 of the binary `1aeb303c…6be52`) at `tools/kissat`.

```sh
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
.venv/bin/python scripts/verify.py                   # default: about an hour, at most 3 processes
.venv/bin/python scripts/verify.py --only upper      # check the upper-bound placements
.venv/bin/python scripts/verify.py --help            # list the other verification steps
.venv/bin/python scripts/verify.py --frame-rehash-all  # the frame step rebuilds every formula hash (~1 CPU hour)
.venv/bin/python scripts/verify.py --lean            # also builds lean/ and checks its axioms (~11 minutes)
.venv/bin/python scripts/verify.py --full            # also reruns the whole n = 26 computation (~15 CPU hours)
.venv/bin/python scripts/verify.py --heavy28         # also reruns a larger part of n = 28 (~6 CPU hours)
.venv/bin/python scripts/verify.py --certify-all --jobs 10   # also replays every certificate formula (~45 CPU hours)
```

`--certify-all` is the certificate-only full verification. For n = 26 and n = 28 it rebuilds every
stage-1 cube formula and every stage-2 placement formula from the committed survivor lists, solves each
with CaDiCaL, checks each DRAT proof with drat-trim and deletes it. It does not rerun the searches,
which the certificates do not depend on. Its work directory `build/certify/` is bound to a manifest of
the board size n, queen count g, hashes of the survivor list, solver, checker and encoders, and the
stage-1 splitting depth T for each colour split. Each level fixes two row choices and two column
choices, giving $16^T$ branches before symmetry reduction. An interrupted run resumes from the
matching manifest. A completed replay writes compacted records to
`data/replay/` and compares them with the original records.

`scripts/verify.py` works as follows:
- Each step writes a JSON file to `verification/`.
- Each gate compares that output, or the committed records, exactly with [claims.json](claims.json).
- The paper's numbers come from the same file, through the generated macros `paper/claims.tex`
  (`scripts/make_claims_tex.py`).
- It writes logs to `verification/<step>.log` and a summary with input and PDF hashes to
  `verification/summary.json`.
- It exits nonzero on any failed gate, LaTeX warning or bad box.
- `verification/` is not tracked, and a run modifies no tracked file. The paper is built in
  `build/paper` with `SOURCE_DATE_EPOCH` from `claims.json`, and the build must be byte-identical to the
  committed `paper/queen-domination.pdf` (`--write-pdf` replaces it).

The default run covers the following steps.
- **build:** compiles the four C programs and fetches and builds CaDiCaL and drat-trim.
- **small:** the full C pipeline for g = n/2 and even n ≤ 18, and for (n, g) = (8, 5), (14, 8). It
  also compares the orbit sets of the two stage-1 programs for every colour split, and for n ≤ 12 with
  brute force.
- **referee:**
  - SAT enumeration of all feasible pairs, compared with stage 1 for n ≤ 18;
  - an independent SAT pipeline for n ≤ 12;
  - direct SAT enumeration of dominating sets for n ≤ 10;
  - the stage-1 DRAT certificate for n = 16 and 18;
  - sanity checks of the two encoders against known positives;
  - `resume_test` (`code/test_resume.py`): the resume regression tests for the certificate driver,
    including the external reviewer's example.
- **records:** consistency of the committed n = 26 records in `data/n26/`:
  - per-part SHA-256 against `MANIFEST`;
  - every one of the 3,360 stage-1 parts present;
  - the two stage-1 programs give the same orbits;
  - one UNSAT, DRAT-verified SAT record per survivor;
  - the certificate's base-CNF hash rebuilt from the survivor list, and a verified record for every cube.
- **sample:** reruns a seeded random sample of the n = 26 computation and compares it with the records:
  - 31 stage-1 parts with their stage-2 runs, compared by SHA-256;
  - SAT instances;
  - certificate cubes, compared by CNF hash, UNSAT and VERIFIED.
- **records28:** consistency of the committed n = 28 records in `data/n28/`:
  - every one of the 16,800 stage-1 parts present, with per-part SHA-256 against `MANIFEST`;
  - one UNSAT, DRAT-verified SAT record per survivor, and nothing else;
  - for every z₀ = 0..7, the certificate's base-CNF hash rebuilt from the survivor list, the cube-orbit
    cover, and a verified record for every cube;
  - the partial runs of the second programs and the cloud ledger;
  - the encoders accept the n = 28 survivors and the 15-queen set (known positives).
- **sample28:** reruns a seeded random sample of the n = 28 computation: 20 stage-1 parts, 40 SAT
  instances and 16 certificate cubes, compared with the records.
- **replay:** the records of the completed `--certify-all` replay in `data/replay/`, compared with the
  original records (`code/certify_all.py --compare`):
  - every one of the 1,528 + 2,600 stage-1 cubes and 10,888 + 118,765 stage-2 formulas is present;
  - each is UNSAT and VERIFIED, with the original CNF hash.
- **frame:** the frame-method records in `data/frame/` (`code/frame/check_frame.py coverage`):
  - for (n, k) = (35, 18), the case list L(35, 18) is rebuilt from first principles and must equal the set
    of case keys in the records;
  - every case is refuted, by a plain UNSAT + VERIFIED record or by a complete cover of verified cube
    records, and there is no SAT record;
  - the counts, CPU hours and proof sizes match the claims;
  - the CNFs of a seeded sample of 2,000 plain and 200 cube records are rebuilt by `enc.py` (and
    `run_hard.build`) and their hashes compared (all 130,111 with `--frame-rehash-all`);
  - the same checks (300 sampled formulas each) for (32, 16), (34, 17), (36, 18), (40, 20), (42, 21),
    (44, 22), (46, 23), (26, 13), (28, 14) and (35, 17).
- **framesample:** re-solves 8 cases for n = 35 and 3 each for n = 32, 34, 36 with CaDiCaL + drat-trim:
  same CNF hash, UNSAT, VERIFIED.
- **frametests:**
  - the brute-force test of the identities;
  - the waste-term test of the encoder;
  - the symmetry-breaking test;
  - the exact solution-set comparison with a theory-free enumeration for 9 pairs (n, k);
  - **framevalid:** the recorded validation runs of the frame method:
    - k = n/2 for even n ≤ 30: SAT exactly for 4, 6, 10, 12, 18, 30;
    - k = (n−1)/2 for odd n ≤ 31: SAT exactly for 3, 11;
    - k = (n+1)/2: SAT for 5, 7, 9, 13, 17, 19, 21, UNSAT for 15;
    - n = 32 with a second encoding and Glucose;
    - every model checked.
- **leandata:** `lean/scripts/check_cases.py` for n = 35 and 32. The case list in
  `lean/QueenDom/Cases<N>Data.lean` must equal the refuted cases in the records and `geom.cases_by_frame`.
- **xcheck:** the cross-check records in `data/xcheck35/` (`code/xcheck35/check_xcheck.py`):
  - the separately written case list equals L(35, 18);
  - the negative controls k = (n−1)/2 for n = 5..35;
  - the complete runs (13, 7) and (15, 8);
  - the zero-deficit differential tests;
  - the 585 hard cases and the 2,200-case sample: all refuted by complete cube trees, with no SAT record;
  - every CNF of the trees (809 + 2,200) rebuilt by `encx.py` and compared by hash.
- **upper:**
  - Kamenetsky's 14-queen set and the independent 14-set of Östergård–Weakley dominate Q₂₆. Their 14-set
    dominates Q₂₇.
  - The 15-set in `data/q28_15.txt` dominates Q₂₈.
  - Weakley's 15-set dominates Q₃₀, and the sets derived from it dominate Q₂₉ (15 queens) and Q₃₁
    (16 queens).
  - The independent 19-set of Östergård–Weakley dominates Q₃₅.
  - **upper_frame:** these sets in `data/frame/` dominate:
    - the 17-, 18-, 19- and 19-sets of Q₃₂, Q₃₄, Q₃₅ and Q₃₆;
    - the 21-, 22-, 23- and 24-sets of Q₄₀, Q₄₂, Q₄₄ and Q₄₆.

    Neuhaus's 22-set dominates Q₄₃, and the Q₄₄ set is that set plus the corner.
- **tamper:** `scripts/tamper.py` copies the tracked files and alters one record at a time, then requires
  the corresponding step to fail. It also requires an unaltered copy to pass. There are 15 cases:
  - n = 28: survivors, certificate cubes, SAT records, a claim, a part record, the 15-set;
  - n = 26: survivors and base hash;
  - frame records: an n = 35 record marked SAT, a cube of a split case dropped, an n = 32 record dropped;
  - the Q₃₅ 19-set;
  - a replay record.
- **lean** (only with `--lean`):
  - `lake exe cache get && lake build` in `lean/`;
  - `lake env lean Axioms.lean`;
  - all 116 reported theorems, including `gamma_35_eq_19_of_cases35_unsat_mixed`, and all 343 case-list
    pieces must depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **paper:** the claims macros and a clean, reproducible LaTeX build.

`--full` additionally reruns the following, comparing every output with the records:
- n = 20 and 22, and (n, g) = (16, 9);
- the whole n = 26 computation: stage 1 (3,360 parts), stage 2, the second stage-1 program (1,080 parts),
  SAT + DRAT on all 10,888 pairs, and all 1,528 certificate cubes.

`--heavy28` additionally reruns, for n = 28:
- stage 1 on all 7,200 parts with z₀ ≤ 5 and on 24 random parts with z₀ = 6, 7;
- SAT + DRAT on 2,000 random survivors;
- the whole stage-1 certificate for z₀ ≤ 6 and 40 random cubes for z₀ = 7.

The full n = 28 stage 1 (about 80 CPU hours) is not part of the script.

`--full` has not been run end to end from this repository. Its parts were run when the records
were made, and the default run reruns a sample of each part.

The replay driver discards the stage-1 DRAT proofs after verification (about 25 GB for n = 26 and 182 GB
for n = 28). Replay regenerates them from the same CNF with the same solver version and options.
The records give each CNF’s SHA-256.

### What is proved and computed in the first paper

#### Frame method (n = 35 and the even confirmations)

**Proved in the paper (Section 2):** facts (E1)–(E5) (Lemma 2.1), the identities (F), (V), (H)
(Theorem 2.2), the covering Proposition 2.3, the soundness of the formulas (Lemma 2.4), residual symmetry
breaking (Lemma 2.5) and the cube cover. `code/frame/PROOFS.md` has the same proofs in the numbering used by
`lean/README.md`. Comments in `enc.py` and `geom.py` that refer to "NOTES" mean these notes.

**Formalised in Lean (`lean/`):**
- Lemma 2.1, Theorem 2.2 and Proposition 2.3;
- the semantic parts of Lemmas 2.4 and 2.5;
- that the case lists of the n = 32 and n = 35 runs are exactly L(n, k);
- the upper-bound sets for n = 32 and n = 35.

The explicit case lists for the other n are not in Lean. They rest on `geom.py`; for n = 40–46 they are
also checked against a separate enumeration.

**Certified by DRAT proofs checked with drat-trim:** every case formula for n = 26, 28, 32, 34, 35, 36, 40,
42, 44, 46 (and (35, 17)).

**Trusted, small and auditable code (not formalised):**
- `code/frame/enc.py`, the formula Φ(case) with its own sequential counter;
- `sbp_clauses` in `code/frame/hard_test.py`, with `layer_vars` and `build` in `code/frame/run_hard.py`;
- the coverage rule in `code/frame/check_frame.py` (as in `final_check35.py`);
- `lean/scripts/check_cases.py`;
- drat-trim.

**Cross-checked:**
- by a separately written enumeration and encoding with Kissat (`code/xcheck35/`): the 585 hard cases and
  a 2,200-case sample;
- for n = 32, by `enc_b.py` with Glucose 4.

#### Line relaxation (n = 26, 28)

**Proved in the paper:** the line relaxation (Lemma 8.2), the symmetry reduction (Lemma 8.3), the
reduction to conditions (a) and (b) (Proposition 8.4), and the symmetry argument for the cube reduction.

**Certified by DRAT proofs checked with drat-trim:** conditions (a) and (b) for n = 26 and n = 28.

**Trusted, small and auditable code:**
- `relax_cnf` in `code/refcheck.py`, which uses PySAT's sequential-counter encoding;
- `build` in `code/sat_place.py`;
- `rep_cubes` and `check_cover` in `code/cert_stage1.py`;
- drat-trim.

#### Literature

This work found the 15-set for Q₂₈ and placements for Q₃₂, Q₃₄, Q₃₅, Q₃₆, Q₄₀, Q₄₂ and Q₄₆.
The verifier also checks published upper-bound placements, including the independent set for Q₃₅.

**Results used from the literature**

- the Q₄₃ set of Neuhaus used for Q₄₄;
- the odd values of Proposition 1.5 for n = 33, 37, 39, 41, 45 (Östergård–Weakley) and the upper bound for
  n = 43 (Neuhaus);
- i(Q₂₈) = 15;
- γ(Q_n) ≥ ⌈n/2⌉ for all n except 3 and 11. The first paper uses this bound in Proposition 1.5.

**External review.** An external AI review (ChatGPT Pro) of the code regenerated all 15 base formulas
and all 4,128 cube formulas of the stage-1 certificates (1,528 for n = 26, 2,600 for n = 28) from the
survivor lists, and their hashes are equal to the recorded ones. It found three defects, now corrected,
none of which affected the claimed values:
- When resumed, `code/cert_stage1.py` reused recorded cubes without checking the header, the base
  formula or each cube's formula hash. It now validates all three and re-solves failed, interrupted or
  mismatched cubes. `code/test_resume.py` includes the reviewer's repro.
- drat-trim did not compile under GCC 14. It now builds with `-D_DEFAULT_SOURCE`.
- The paper omitted the exceptions n = 3, 11 when stating the range of γ(Q_n) for n ≤ 120.

Every recorded cube's formula hash was computed from the exact CNF text given to the solver. The n = 28,
z₀ = 7 certificate run was stopped once, after 292 of its 1,072 cubes, and resumed with the same
arguments and the same, unchanged survivor list; only the number of processes changed.

**Main residual risks:**
- errors in the short encoders (Layer 2 of the frame method is not formalised):
  - the relaxation encoders are cross-checked by agreement with two independent search programs for
    n ≤ 18 and by known positives at n = 26 and 28;
  - the frame encoder is cross-checked by exact solution sets for small (n, k), known values, planted
    positives and the second encodings;
  - for odd boards with k = (n+1)/2 the only negative control is n = 15;
- errors in drat-trim;
- errors in the hand proofs of the relaxation (those of the frame method are formalised in Lean).

No independent human review has been recorded.

### Files for the first paper

- `paper/`: manuscript, generated `claims.tex`.
- `code/`:
  - `stage1.c`: stage 1;
  - `stage1_v.c`: second stage-1 program;
  - `brute_ab.c`: all pairs, no pruning;
  - `place.c`: stage 2;
  - `sat_place.py`: stage-2 CNF + CaDiCaL + drat-trim;
  - `refcheck.py`: the referee's SAT checks and `relax_cnf`;
  - `cert_stage1.py`: the stage-1 certificate;
  - `pipeline.py`: the small-n driver;
  - `run_n26.py`, `run_n28.py`: n = 26 and n = 28 reruns;
  - `check_records.py`, `check_records28.py`: record checks;
  - `encode_check28.py`: n = 28 known positives for the encoders;
  - `check_upper.py`: the upper-bound sets;
  - `certify_all.py`: the certificate-only full replay (`verify.py --certify-all`);
  - `test_resume.py`: resume regression tests for `cert_stage1.py`;
  - `modal_stage1.py`: the cloud driver used for part of the n = 28 stage 1.
  - `frame/`: the frame method. The original Q₃₅ versions of `enc.py` and `geom.py` are in
    [revision bc37cb0](https://github.com/jasondavies/queen-domination/tree/bc37cb0a1c0d1f70ba93fe1c6c7eb04d6773e25e/code/frame).
    Both match the [recorded source hashes](data/frame/SHA256SUMS_code_n35run.txt).
    The current `geom.py` still matches. The current `enc.py` accepts an optional
    `queen_cardinality` argument and uses the original `exactly` function by default.
    - `geom.py`: frames, the action of the symmetries on cases, admissibility, `cases_by_frame` = L(n, k);
    - `enc.py`: the formula Φ(case), with its own sequential counter;
    - `enc_b.py`: the second encoding used for n = 32;
    - `run_cases.py`, `run_hard.py`, `hard_test.py`, `plan35.py`: the drivers (DRAT mode: CaDiCaL +
      drat-trim). Residual symmetry breaking and cubes are in `hard_test.py` and `run_hard.py`;
    - `final_check35.py`, `check_hard.py`, `check_records.py`, `status35.py`: the checkers used at run
      time, on uncompressed records;
    - `check_frame.py`: the checks run by `verify.py`;
    - `verify_identities.py`, `test_enc.py`, `test_waste.py`, `test_sbp.py`: tests;
    - `find_plus1.py`: the SAT search for the upper-bound sets;
    - `final_check40.py`: the final check used for n = 40–46. It rebuilds the case list independently with a
      Burnside count, then calls `final_check35.py`;
    - `q44_from_q43.py`: the Q₄₄ set from Neuhaus's Q₄₃ set;
    - `find_odd_perm.py`: an unsuccessful search variant, kept for the record;
    - `PROOFS.md`: the proofs.
  - `xcheck35/`: the independent cross-check:
    - `cases.py`: the separate case list;
    - `cnf.py`, `encx.py`: encoding X;
    - `xrun.py`, `ksolve.py`: Kissat driver;
    - `xcover.py`: tree coverage;
    - `diff_cases.py`, `plain_indep.py`: differential tests;
    - `test_cnf.py`, `test_sets.py`, `planted_x.py`: tests;
    - `check_xcheck.py`: the checks run by `verify.py`.
- `scripts/`: `verify.py`, `tamper.py`, `make_claims_tex.py`, `get_tools.sh`.
- `lean/`: the Lean 4 formalisation; see `lean/README.md` (build, map from the proofs to Lean, what is
  outside Lean) and `lean/AXIOMS.txt`.
- `data/n26/`: the n = 26 records:
  - `survivors.txt`: the 10,888 pairs;
  - `MANIFEST`: per-part SHA-256 of the stage-1 and stage-2 outputs;
  - `stage1_parts.txt` and `stage2_logs.txt`: logs of the two stages;
  - `stage2_place.txt`: stage-2 results;
  - `survivors_v.txt` and `stage1_v_parts.txt`: output of the second stage-1 program;
  - `sat_stage2.txt`: the SAT/DRAT records;
  - `cert_stage1_z*.jsonl`: the certificate records.
- `data/n28/`: the n = 28 records (`.xz` files are xz-compressed text):
  - `survivors.txt.xz`: the 118,765 pairs;
  - `MANIFEST`: per-part SHA-256 of the stage-1 outputs, in the order of `survivors.txt.xz`;
  - `stage1_parts.txt.xz`: stage-1 logs, one per part, with where the part ran;
  - `sat_stage2.txt.xz`: the SAT/DRAT records;
  - `cert_stage1_z*.jsonl`: the certificate records;
  - `stage1_v_parts.txt.xz`, `survivors_v.txt`: the partial second stage-1 run;
  - `stage2_place.txt`, `stage2_logs.txt`: the partial branch-and-bound stage 2;
  - `modal_parts.tsv.xz`, `modal_calls.tsv`: the cloud ledger.

  In these records the program names `lines2` and `lines_v` are `code/stage1.c` and `code/stage1_v.c`
  under their working names. The files used then differed only in comments and one usage string.
- `data/replay/n26/`, `data/replay/n28/`: records of the completed certificate replay (`--certify-all`).
  Each directory has the manifest, the cube records and the stage-2 records.
- `data/frame/`: frame-method records (`.jsonl.xz`: one JSON line per case or cube, with case, cube,
  `cnf_sha256`, result, drat status, CPU times, proof size):
  - `d_35_18.jsonl.xz`, `d_35_18_sq.jsonl.xz`, `h_35_18.jsonl.xz`: n = 35 phases 1, 2, 3;
  - `d_{26_13,28_14,32_16,34_17,36_18,40_20,42_21,44_22,46_23,35_17}.jsonl.xz`: the other runs;
  - `final_check_{40_20,42_21,44_22,46_23}.json`, `n40.log` to `n46.log`, `even42_46.log`: the final checks
    (independent case list, coverage, full CNF rehash) and the run logs for n = 40–46;
  - `hard35_cases.jsonl`: the 585 phase-3 cases;
  - `final_check_35_18.json`, `check_hard_35_18.json`: the checks at the end of the run, all CNF hashes
    rebuilt;
  - `n35_master.log`: the run log;
  - `SHA256SUMS_*.txt`: hashes of code and uncompressed records at run time;
  - `enc_as_of_n32_run.py`: the encoder version of the n = 32 run. Its default output is byte-identical,
    see `d_32_16.check*.json`;
  - `plus1_{32,34,36}.json`, `q35_19.json`, `q{40_21,42_22,44_23,46_24}.json`: the upper-bound sets;
  - `neuhaus/appendix_01_q43_01cover.txt`: Neuhaus's 22-set of Q₄₃. It is from
    github.com/stefanneuhaus/queens-domination-solutions, CC BY 4.0, unchanged;
  - `validation/`: records of the validation runs (`v_*` even, `om_*` and `o_*` odd, `vb_*` second
    encoding), `planted.log` and `planted{40,42,44,46}.log`.
- `data/xcheck35/`: cross-check records:
  - `hard_cases_35_18.jsonl.xz`, `sample_cases_35_18.jsonl.xz`: inputs;
  - `x_hard_35_18.jsonl.xz`, `x_sample_35_18.jsonl.xz`: results;
  - `xcover_hard.json`, `xcover_sample.json`: the tree checks with full rehash at the end of the run;
  - `ctl/`: controls;
  - `logs/`: test logs.
- `data/validation/`: part logs of the n = 20, 22, 24 runs.
- `data/kamenetsky26.txt`: Kamenetsky's 14-queen set.
- `data/q28_15.txt`: a 15-queen dominating set of Q₂₈.
- Upper-bound sets for Q₃₂ to Q₄₆ are in `data/frame/`. The Östergård–Weakley sets are in
  `code/check_upper.py`.
- `verification/` (not tracked): outputs of verification runs.

### Authorship and AI disclosure for the Q₃₅ paper

Author: Jason Davies.
- AI systems produced the mathematics, the code, the Lean formalisation and the manuscript: Claude Opus 5.5
  (Anthropic), via Claude Code, under the author's direction.
- The frame/deficit case split was first proposed in an earlier, uncertified attempt by Claude Fable 5.2
  (Claude for web), run by the author. It was re-derived, proved and reimplemented here, and compared
  with that attempt's logs only afterwards.
- An independent AI referee reviewed the work and wrote the SAT-based checks and the stage-1
  certificate. An external AI review (ChatGPT Pro) of the code found the defects listed above.
  The AI system's literature search missed the prior work of Hint and Conquer and of Neuhaus, so the
  first published version of this repository and of the OEIS entry presented the values as new. This
  was corrected. In the Q₃₅ paper, the author declared that he had not read that manuscript or checked
  its arguments.

The Q₄₇ paper gives its own disclosure in the implementation paragraph. It records AI assistance in
drafting the paper, implementing the arithmetic reductions and verification software, and examining
the computational records.

## License

The repository uses the [Apache License 2.0](LICENSE), except for S. Neuhaus’s file
`data/frame/neuhaus/appendix_01_q43_01cover.txt`, whose header gives its CC BY 4.0 licence.
CaDiCaL, drat-trim and Kissat are separate tools under the MIT licence. The Lean sources use Mathlib
(Apache 2.0), which `lake` downloads.
