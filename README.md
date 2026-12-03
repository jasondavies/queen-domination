# Dominating $n \times n$ chessboards with $n/2$ queens

**Weakley’s Conjecture 4.** For every even $n>4$, if $n/2$ queens dominate an $n\times n$ chessboard, all the queens occupy squares of the same colour.

The paper proves this conjecture and determines exactly when $n/2$ queens suffice. Writing $\gamma(Q_n)$ for the fewest queens that cover the board, the classification for positive even $n$ is

$$
\gamma(Q_n)=n/2 \quad\Longleftrightarrow\quad n\in\{2,4,6,10,12,18,30,130,238\}.
$$

Weakley gave placements at the first eight orders. The paper supplies a 119-queen placement at order 238. Together with the odd-board theorem of Finozhenok and Weakley, the classification makes 238 the largest board order of either parity at which at most $n/2$ queens suffice.

[Read the paper (PDF)](paper/queen-domination-half-bound.pdf) · [Hexagon](https://hexagonmath.org/2612.00256) · [LaTeX source](paper/queen-domination-half-bound.tex) · [Proof notes](paper/weakley-conjecture-4.md) · [Replay the computations](#replay-the-half-board-computations) · [Earlier papers and certificates](#earlier-papers-and-certificates)

![Two 238 × 238 board diagrams showing the 119-queen and independent 120-queen placements.](paper/q238_witnesses.svg)

*Both placements cover all 56,644 squares using queens of one square colour. The segment on the left joins the only attacking pair.*

## Consequences for domination numbers

Together with earlier work and 26 new placements, these results determine $\gamma(Q_n)$ for every order through 74 and every even order through **240**. At every even $n\le240$ outside the displayed equality list, $\gamma(Q_n)=n/2+1$. [OEIS A075458](https://oeis.org/A075458)

The **independent domination number** $i(Q_n)$ is the fewest pairwise nonattacking queens that cover the board. For every even $n\le240$, it is $n/2+1$ except at $2$ and $10$, where it is $n/2$. Fifty new placements complete this range. Independence costs one extra queen at orders $4,6,12,18,30,130,238$ and nowhere else in this even range. [Independent placements and proof](paper/weakley-conjecture-4.md#independent-domination-through-240)

- **Even orders through 134.** Outside the displayed list, $\gamma(Q_n)=n/2+1$ throughout this range. Placements adapted from Neuhaus and from Östergård and Weakley give $\gamma(Q_{124})=63$ and $\gamma(Q_{128})=65$. [124-board coordinates](data/frame/q124_63.json) · [128-board coordinates](data/frame/q128_65.json)
- **Orders 134 to 198.** Earlier constructions give $\gamma(Q_n)=n/2+1$ at 23 of the 33 even orders in this interval, and new placements attain the same bound at the remaining ten orders, namely 136, 148, 152, 156, 168, 172, 180, 188, 192 and 196. At order 192, for example, 48 reflected pairs and one corner queen cover the board. [Placements and proof](paper/weakley-conjecture-4.md#new-placements-from-134-through-198) · [Coordinate verifier](code/frame/check_even_sequence_witnesses.py) · [Neuhaus, Appendix C](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=135)
- **Orders 200 to 240.** Sixteen further placements attain $n/2+1$ between 200 and 236. Neuhaus obtained $\gamma(Q_{214})=108$ and $\gamma(Q_{222})=112$. Adaptations of Kong's placement give $\gamma(Q_{220})=i(Q_{220})=111$ and $i(Q_{222})=112$. At orders $237,238,239,240$ the ordinary values are $119,119,120,121$, respectively, and $i(Q_{238})=120$. [Sixteen placements and proof](paper/weakley-conjecture-4.md#even-orders-from-200-through-240) · [119-queen placement on $Q_{238}$](data/frame/q238_119.json) · [Independent 120-queen placement](data/frame/q238_independent_120.json)

At order 74, the classification rules out 37 queens. The known independent placement of 38 queens then gives a second proof of $\gamma(Q_{74})=i(Q_{74})=38$. The earlier lower-bound proof checked 18,310 SAT refutations. [38-queen placement](data/frame/q74_independent_38.json) · [Earlier certificate counts](data/frame/q74_release/README.md)

## Replay the half-board computations

From the repository root, use Python 3.11 or later and a C++20 compiler. The default replay checks the repository placements, finite enumerations, interpolation identities and symbolic calculations. [Verification driver](scripts/verify_half_bound.py) · [Pinned Python requirements](requirements-half-bound.txt)

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-half-bound.txt
.venv/bin/python scripts/verify_half_bound.py
```

To regenerate the 527 order-30 and 1,150 supplementary radius-model SAT proofs and check each with DRAT-trim, run

```sh
sh scripts/get_tools.sh
.venv/bin/python scripts/verify_half_bound.py --sat --manifest verification/half-bound-sat.json
```

Each run writes a JSON manifest with the Git revision, environment, checks run or skipped, and finite counts. A SAT replay also records the five aggregate formula digests and proof-byte totals. Pass `--neuhaus-dir` and `--kong-json` to replay the nine independent constructions from the published coordinates. [Neuhaus's coordinate directory](https://github.com/stefanneuhaus/queens-domination-solutions/tree/d0773ff20979af17d78cc2180bf219f96196f278/phd_thesis_appendix) · [Kong's coordinate file](https://github.com/YixiangKong/q221-queen-domination/blob/db39360417574c8ff1b3dc39952a7740a35b408f/data/q221_111_queens.json)

A clean checkout of revision `1579c2d494b6` passed all 27 checks with both coordinate sources supplied. DRAT-trim verified all 1,677 proofs. The paper (Hexagon v2) cites `e1aa5ad39fc2`, which includes the through-240 certificates, their verifier and the Lean development. [Reference run manifest](data/replay/half-bound.json) · [Cited software revision](https://github.com/jasondavies/queen-domination/tree/e1aa5ad39fc283c7c79831f3abd8a9b41f1de22d)

The universal conclusion follows from the geometric and inductive arguments in the paper. Appendix B identifies what each computation checks and lists the individual replay commands. To build the PDF with TeX Live, run `latexmk -cd -pdf paper/queen-domination-half-bound.tex`. [Manuscript source](paper/queen-domination-half-bound.tex)

## Earlier papers and certificates

The three earlier papers give DRAT-certified lower bounds and matching placements on the following boards.

- **$\gamma(Q_{35}) = i(Q_{35}) = 19$** and certified values through $n = 46$ ([first paper](paper/queen-domination.pdf) · [LaTeX](paper/queen-domination.tex) · [Hexagon](https://hexagonmath.org/2611.00830v1) · [OEIS A075458](https://oeis.org/A075458))
- **$\gamma(Q_{47}) = i(Q_{47}) = 25$** ([second paper](paper/q47-domination.pdf) · [LaTeX](paper/q47-domination.tex) · [Hexagon](https://hexagonmath.org/2611.01246v1))
- **$\gamma(Q_{51}) = i(Q_{51}) = 27$**, **$\gamma(Q_{59}) = i(Q_{59}) = 31$**, **$\gamma(Q_{63}) = i(Q_{63}) = 33$**, **$\gamma(Q_{67}) = i(Q_{67}) = 35$**, and **$\gamma(Q_{74}) = i(Q_{74}) = 38$**, plus independent proofs of $\gamma(Q_{66}) = 34$, $\gamma(Q_{68}) = 35$, $\gamma(Q_{70}) = 36$ and $\gamma(Q_{72}) = 37$ (first established by S. Dubiel) with $i(Q_{66}) = 34$, $i(Q_{70}) = 36$, $i(Q_{72}) = 37$ ([third paper](paper/q74-domination.pdf) · [LaTeX](paper/q74-domination.tex) · [Hexagon](https://hexagonmath.org/2612.00146v2))

Combined with Đukić's $\gamma(Q_{48}) = 25$ ([Zenodo](https://doi.org/10.5281/zenodo.24537290)), Östergård and Weakley's odd values ([EJC](https://doi.org/10.37236/1573)), Neuhaus's odd constructions including $\gamma(Q_{71}) = 36$ ([dissertation](https://kups.ub.uni-koeln.de/2916/)), E. Chan's even boards from $Q_{50}$ through $Q_{64}$ ([paper](https://hexagonmath.org/pdf/2611.01169v1)), and S. Dubiel's $Q_{66}$, $Q_{68}$, $Q_{70}$ and $Q_{72}$ ([Zenodo](https://doi.org/10.5281/zenodo.24689170), [2](https://doi.org/10.5281/zenodo.24707692), [3](https://doi.org/10.5281/zenodo.24707719), [4](https://doi.org/10.5281/zenodo.24715301)), this determines $\gamma(Q_n)$ for every **$n \le 74$**. The first odd order left open by these results is 75.

![Independent dominating sets for Q67 (35 queens) and Q74 (38 queens)](paper/q67_q74_witnesses.svg)

### SAT certificates and witnesses

| Board | Result | Upper-bound witness | Canonical roots | Arith. excluded | SAT leaves | Selected CPU | Portable release |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| **$Q_{74}$** | $\gamma = i = 38$ | [38-set](data/frame/q74_independent_38.json) (mono. indep.) | 44,310 | 26,015 | 18,310 | 5.18 h | [q74_release](data/frame/q74_release/README.md) (1.37 MB) |
| **$Q_{72}$** | $\gamma = i = 37$ | [37-set](data/frame/q72_independent_37.json) (mono. indep.) | 40,317 | 0 | 40,329 | 9.79 h | [q72_release](data/frame/q72_release/README.md) (2.93 MB) |
| **$Q_{70}$** | $\gamma = i = 36$ | [36-set](data/frame/q70_independent_36.json) (mono. indep.) | 36,290 | 21,255 | 15,050 | 3.07 h | [q70_release](data/frame/q70_release/README.md) (1.13 MB) |
| **$Q_{68}$** | $\gamma = 35$ | [35-set](data/frame/q68_35.json) (mono.) | 32,867 | 0 | 32,879 | 5.97 h | [q68_release](data/frame/q68_release/README.md) (2.39 MB) |
| **$Q_{67}$** | $\gamma = i = 35$ | [35-set](data/frame/q67_independent_35.json) (sym. indep.) | 278,447 | 27,291 | 320,651 | 378.82 h | [q67_release](data/frame/q67_release/README.md) (23.3 MB) |
| **$Q_{66}$** | $\gamma = i = 34$ | [34-set](data/frame/q66_independent_34.json) (mono. indep.) | 29,412 | 17,265 | 12,162 | 2.54 h | [q66_release](data/frame/q66_release/README.md) (913 KB) |
| **$Q_{63}$** | $\gamma = i = 33$ | [33-set](data/frame/q63_independent_33.json) (sym. indep.) | 224,181 | 21,828 | 249,102 | 238.46 h | [q63_release](data/frame/q63_release/README.md) (17.3 MB) |
| **$Q_{59}$** | $\gamma = i = 31$ | [31-set](data/frame/q59_independent_31.json) (sym. indep.) | 178,255 | 17,104 | 198,678 | 178.81 h | [q59_release](data/frame/q59_release/README.md) (13.8 MB) |
| **$Q_{51}$** | $\gamma = i = 27$ | [27-set](data/frame/q51_independent_27.json) (sym. indep.) | 107,902 | 0 | 135,652 | 130.80 h | [q51_release](data/frame/q51_release/README.md) (9.8 MB) |
| **$Q_{47}$** | $\gamma = i = 25$ | [25-set](data/frame/q47_independent_25.json) · [24+1](data/frame/q47_24_one_hole.json) | 91,017 | 199 | 128,145 | ~280 h | [q47_release](data/frame/q47_release/README.md) (+ 3,203 core) |
| **$Q_{40}, Q_{42}, Q_{44}, Q_{46}$** | $\gamma = \frac{n}{2} + 1$ | [q40](data/frame/q40_21.json)–[q46](data/frame/q46_24.json) | 24,871–40,728 | 0 | 1 per root | — | `scripts/verify.py` |
| **$Q_{35}$** | $\gamma = i = 19$ | [q35_19](data/frame/q35_19.json) · OW 19-set | 128,941 | 0 | 130,111 | 80.7 h | `scripts/verify.py` + `lean/` |
| **$Q_{26}, Q_{28}, Q_{32}, Q_{34}, Q_{36}$** | $\gamma = \frac{n}{2} + 1$ | [check_upper.py](code/check_upper.py) · `data/frame/` | — | — | DRAT + 2-stage | — | `scripts/verify.py` (confirmations) |

### Dependencies for the earlier SAT certificates

Requires Python 3.11+ (3.12 for `scripts/verify.py`), `zstd`, and a C/C++ toolchain (`latexmk` / TeX Live is additionally required by `scripts/verify.py`'s default first-paper PDF check, and Lean 4 `v4.35.0` for `lean/`). From the repository root, install dependencies and build the pinned CaDiCaL (rel-3.1.0) and `drat-trim` (`2e3b2dc`) binaries:

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Verify portable releases ($Q_{47}, Q_{51}, Q_{59}, Q_{63}, Q_{66}, Q_{67}, Q_{68}, Q_{70}, Q_{72}, Q_{74}$)

Each release has an identical standalone verifier (`code/frame/replay_q<N>_archive.py`) and its own detailed verification guide under `data/frame/q<N>_release/README.md`:

```sh
# Quick structural check (~2 s for Q66-Q74 even, ~7-25 s for Q47-Q67 odd):
# checks upper-bound witness, moment exclusions, complete census,
# arithmetic exclusions, symmetry references, and exact cube partitions.
.venv/bin/python code/frame/replay_q74_archive.py data/frame/q74_release/proof-index.jsonl.zst --index-only

# Full SAT + DRAT replay (rebuilds every CNF, checks SHA-256, runs CaDiCaL + drat-trim;
# resumable via --record; ~20-75 min on 8 cores for even boards, ~16-48 h for odd boards):
.venv/bin/python code/frame/replay_q74_archive.py data/frame/q74_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q74-replay.jsonl
```

Replace `74` with `47`, `51`, `59`, `63`, `66`, `67`, `68`, `70`, or `72` for the corresponding board. Add `--case ml,mr,mb,mt,dR,dC,dT,dS` (and optionally `--cube <bits>`) to replay a single frame or leaf. For $Q_{47}$, `--certificates-only` also replays all 3,402 core and arithmetic leaves in 166 representatives. For $Q_{67}$, `--check-orthodox-sat` freshly replays the 28-queen `EE` orthodox DRAT certificate (~61 s).

To verify **all four pre-SAT mathematical pruning layers** across $Q_{47}\text{–}Q_{74}$ in pure Lean 4 core (16 modules, zero Mathlib, zero `sorry`, zero `native_decide`) and cross-check their executable predicates against the live Python pipeline:

```sh
# Clean from-scratch pure Lean 4 core build + axiom audit (~2.8 min wall):
bash lean/check_q74.sh

# Cross-check executable Lean predicates vs Python (501,534 evaluations, 0 mismatches):
.venv/bin/python code/frame/test_lean_q74_equivalence.py
```

### Verify the first paper ($Q_{35}$ and $n \le 46$)

```sh
.venv/bin/python scripts/verify.py                     # default (~1 h): all gates, samples, paper build
.venv/bin/python scripts/verify.py --only upper        # check upper-bound placements only
.venv/bin/python scripts/verify.py --frame-rehash-all  # rebuild all 130,111 Q35 formula hashes (~1 CPU h)
.venv/bin/python scripts/verify.py --lean              # build lean/ and verify axiom footprint (~11 min)
.venv/bin/python scripts/verify.py --certify-all --jobs 10  # full Q26/Q28 certificate replay (~45 CPU h)
```

See `--help` for `--full` and `--heavy28`. `scripts/verify.py` compares every step against [claims.json](claims.json) and verifies that `paper/queen-domination.pdf` builds byte-identically.

---

### Proof architecture ($Q_{47}\text{–}Q_{74}$)

All boards use the **frame method**: split any hypothetical dominating set by the bounding box of its outermost empty rows and columns (the *frame*) and by the four line-family deficits $(d_R, d_C, d_T, d_S)$, then eliminate every surviving 8-tuple via exact counting identities, diagonal moments, and DRAT-verified SAT refutations.

#### Even boards $Q_{66}, Q_{68}, Q_{70}, Q_{72}, Q_{74}$ ($\gamma = 34\text{–}38$, 1 December 2026)

- **Witnesses.** Monochromatic independent placements on $\{0, 2, \dots, n-2\}^2 \cup \{(n-1, n-1)\}$ for $Q_{66}$ ([q66_independent_34.json](data/frame/q66_independent_34.json)), $Q_{70}$ ([q70_independent_36.json](data/frame/q70_independent_36.json)), $Q_{72}$ ([q72_independent_37.json](data/frame/q72_independent_37.json)), and $Q_{74}$ ([q74_independent_38.json](data/frame/q74_independent_38.json)), plus a monochromatic 35-queen dominating set for $Q_{68}$ ([q68_35.json](data/frame/q68_35.json)).
- **Lower bound (no orthodox assumption; all solved locally):**
  1. *Tightened even census* ([even_census.py](code/frame/even_census.py)): distinct-missing-diagonal / corner-capacity bounds cut ~80.6%–80.8% of admissible 8-tuples, and 8-parameter symmetry reduces survivors to **29,412** ($Q_{66}$), **32,867** ($Q_{68}$), **36,290** ($Q_{70}$), **40,317** ($Q_{72}$), and **44,310** ($Q_{74}$) canonical representatives.
  2. *Arithmetic colour-parity exclusions* ([even_enc_opt.py](code/frame/even_enc_opt.py)): on $n \equiv 2 \pmod 4$, **17,265** ($Q_{66}$), **21,255** ($Q_{70}$), and **26,015** ($Q_{74}$) representatives have empty colour-perimeter split sets and close with zero SAT calls (~58.7%).
  3. *Odd-line monochromatic moment exclusion* ([even_monochromatic_moments.py](code/frame/even_monochromatic_moments.py) for $Q_{66}$, generalised to arbitrary even $n$ in [even_oddline_moments.py](code/frame/even_oddline_moments.py) with an independent brute-force cross-check): exact 1st+2nd integer diagonal-moment identities rule out all $(n/2)$-queen covers occupying $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, n-1\}$ (Weakley's $Q_{30}$ shape), closing the 4–5 `(0,1,0,1,0,0,dT,dS)` `d11` leaves (`colour-even-no-odd-perm`) in 0.10–6.56 s each.
  4. *SAT closeout:* **12,162** / **32,879** / **15,050** / **40,329** / **18,310** DRAT-verified leaves (all max depth `dL0`) in **2.54** / **5.97** / **3.07** / **9.79** / **5.18** selected CPU-hours (`26.55` CPU-h total).
- **Details & soundness:** [Q₆₆](data/frame/q66_release/README.md) ([audit](data/frame/q66_closeout.json)) · [Q₆₈](data/frame/q68_release/README.md) ([audit](data/frame/q68_closeout.json)) · [Q₇₀](data/frame/q70_release/README.md) ([audit](data/frame/q70_closeout.json)) · [Q₇₂](data/frame/q72_release/README.md) ([audit](data/frame/q72_closeout.json)) · [Q₇₄](data/frame/q74_release/README.md) ([audit](data/frame/q74_closeout.json)) · [test_even_enc_opt.py](code/frame/test_even_enc_opt.py).

#### Odd boards $Q_{59}, Q_{63}, Q_{67}$ ($\gamma = i = 31, 33, 35$, 30 Nov – 1 Dec 2026)

- **Witnesses.** Centrally symmetric, monochromatic independent placements: [q59_independent_31.json](data/frame/q59_independent_31.json), [q63_independent_33.json](data/frame/q63_independent_33.json), and [q67_independent_35.json](data/frame/q67_independent_35.json).
- **Lower bound.** All three share the same pinned encoder pipeline ([odd_enc_q59.py](code/frame/odd_enc_q59.py) + [odd_diag_repeats.py](code/frame/odd_diag_repeats.py), validated in [test_odd_enc_q59.py](code/frame/test_odd_enc_q59.py) on 187 positive covers and full DRAT refutation of $Q_{15}$):
  1. *Global orthodox exclusion:* two independent diagonal-moment enumerators ([odd_orthodox_moments.py](code/frame/odd_orthodox_moments.py) and [check_q51_orthodox_independent.py](code/frame/check_q51_orthodox_independent.py)) find zero compatible moment keys across all six profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`) on $Q_{59}$ and $Q_{63}$. On $Q_{67}$, both find 0 non-`EE` hits and 2 mirror `EE` moment candidates (`(dt, ds) ∈ {(1,3), (3,1)}`), which we exclude by **two independent methods**: (a) an exact `576 < 578` sum-of-maxima contradiction formally verified in pure Lean 4 core ([Q67Orthodox.lean](lean/QueenDom/Q67Orthodox.lean), zero `sorry`, zero `native_decide`), and (b) an independent DRAT-verified 28-queen exact-multiplicity SAT certificate ([q67_orthodox_exclusion.py](code/frame/q67_orthodox_exclusion.py), 336 allowed cells, 598 variables, 8,547 clauses, solved by CaDiCaL and checked by `drat-trim` in ~61 s, backed by exhaustive positive-control regression tests in [test_q67_orthodox_exclusion.py](code/frame/test_q67_orthodox_exclusion.py)). Every surviving cover is therefore nonorthodox ($z_0 \in \{k/2-1,k/2,k/2+1\}$).
  2. *Tightened census* ([odd_census.py](code/frame/odd_census.py)): reduces 849,031 → **178,255** ($Q_{59}$), 1,082,432 → **224,181** ($Q_{63}$), and 1,360,917 → **278,447** ($Q_{67}$) canonical roots.
  3. *Arithmetic + SAT closeout:* `is_colour_arith_excluded` removes **17,104** / **21,828** / **27,291** non-square `d4` roots with zero SAT calls. Sound `atmost`-only `ITotalizer` base counters, colour-split square profile + forced corner-waste bounds, collapsed `d0` branches, 4-way box-diagonal splitting (`d00..d11`), and diagonal-repeat bounds (`colour-q59-diagrep` on 3 / 5 / 10 `d11` leaves) close all remaining roots in **178.81** / **238.46** / **378.82** selected CPU-h (`198,678` / `249,102` / `320,651` DRAT-verified leaves).
- **Details:** [Q₅₉](data/frame/q59_release/README.md) ([audit](data/frame/q59_closeout.json)) · [Q₆₃](data/frame/q63_release/README.md) ([audit](data/frame/q63_closeout.json)) · [Q₆₇](data/frame/q67_release/README.md) ([audit](data/frame/q67_closeout.json)).

#### $Q_{51}$ ($\gamma = i = 27$, 30 November 2026)

- **Witness.** Centrally symmetric independent 27-queen placement ([q51_independent_27.json](data/frame/q51_independent_27.json)).
- **Lower bound.** Uses the same two independent global orthodox moment exclusions and tightened census (497,201 → **107,902** canonical roots + 7,914 symmetry refs), closed by **135,652** DRAT-verified leaves (max depth 5; **130.80 selected CPU-h**) using two uniform encodings (`colour-opt`: 62,402; `frame-opt`: 73,250) in [odd_enc_opt.py](code/frame/odd_enc_opt.py) (validated by [test_odd_enc_opt.py](code/frame/test_odd_enc_opt.py)).
- **Details:** [Q₅₁ release guide](data/frame/q51_release/README.md) · [q51_closeout.json](data/frame/q51_closeout.json).

#### $Q_{47}$ ($\gamma = i = 25$, 27 November 2026)

- **Paper:** [paper/q47-domination.pdf](paper/q47-domination.pdf) ([LaTeX](paper/q47-domination.tex) · [Hexagon](https://hexagonmath.org/2611.01246v1)).
- **Witnesses.** 24 queens with one hole at `(7, 46)` plus one queen there ([q47_24_one_hole.json](data/frame/q47_24_one_hole.json)) and Östergård–Weakley's independent 25-queen placement ([q47_independent_25.json](data/frame/q47_independent_25.json)).
- **Lower bound.** Margin bounds ([odd_margin_bounds.py](code/frame/odd_margin_bounds.py)) reduce 369,412 cases to 98,114 survivors (**91,017** canonical representatives). The published index contains **131,547** leaves across six rules: `frame` (126,101), `colour` (1,982), `legacy` (62), `core` (3,203 reusing 1,527 DRAT certificates), `axis` (182 parity-profile exclusions), and `mixed-moments` (17). An independent enumerator ([check_q47_orthodox_enumeration.py](code/frame/check_q47_orthodox_enumeration.py)) checks the orthodox exclusion, and [check_q47_terminal_enumeration.py](code/frame/check_q47_terminal_enumeration.py) checks all 15 original terminal moment branches without SAT.
- **Details:** [Q₄₇ release guide](data/frame/q47_release/README.md) · [q47_closeout.json](data/frame/q47_closeout.json).

#### Pure Lean 4 core formalisation of all $Q_{47}\text{–}Q_{74}$ pre-SAT pruning layers (`lean/check_q74.sh`)

Every mathematical pruning layer applied before SAT across $Q_{47}\text{–}Q_{74}$ is formally verified in **pure Lean 4 core (`v4.35.0`, zero Mathlib, zero `sorry`, zero `native_decide`)**, with every theorem depending solely on `[propext, Classical.choice, Quot.sound]`:

1. **Corner-capacity census bounds** ([CensusTight.lean](lean/QueenDom/CensusTight.lean)): proves soundness of both `excludedTightOdd` (`odd_census.excluded_tight`) and `excludedTightEven` (`even_census.excluded_even`).
2. **Colour splits, square profiles, arithmetic exclusions & diagonal repeats** ([GridNullstellensatz.lean](lean/QueenDom/GridNullstellensatz.lean), [ColourAndDiagRep.lean](lean/QueenDom/ColourAndDiagRep.lean)): proves the Combinatorial Nullstellensatz diagonal-covering lemma (`grid_diag_cover_le`, `grid_diag_cover_eq_even`), nonorthodox colour-split bounds (`nonorthodox_color_split`, `forces_equal_colors_opt_sound`), forced corner waste (`corner_waste_min_sound`), colour-split square profile (`square_profile_color_sound`), odd and even arithmetic colour-perimeter exclusions (`isColourArithExcludedOdd_sound`, `isEvenArithExcluded_sound`), and both diagonal-repeat bounds (`line_count_le_one_plus_deficit`, `repeated_lines_le_deficit`).
3. **Even-board odd-line monochromatic moment exclusion** ([EvenOddlineMoments.lean](lean/QueenDom/EvenOddlineMoments.lean)): proves `evenOddlineExcluded_sound` and kernel-verifies `no_oddline_cover_q66`, `q68`, `q70`, `q72`, and `q74` (`by decide`).
4. **End-to-end six-profile odd-board orthodox exclusion** ([OddOrthodoxComplete.lean](lean/QueenDom/OddOrthodoxComplete.lean), built on [OddOrthodoxProfiles.lean](lean/QueenDom/OddOrthodoxProfiles.lean), [OddOrthodoxArith.lean](lean/QueenDom/OddOrthodoxArith.lean), [OddOrthodoxPureCheckers.lean](lean/QueenDom/OddOrthodoxPureCheckers.lean), [OddOrthodoxHoleCheckers.lean](lean/QueenDom/OddOrthodoxHoleCheckers.lean), and [Q67Orthodox.lean](lean/QueenDom/Q67Orthodox.lean)): proves the six-profile classification, Combinatorial Nullstellensatz forcing of $(x_0, y_0) \in D$ in `OO_2`, general `OO_1` without assuming $y_{\mathrm{dup}} = y_0$, soundness of all six moment checkers, and kernel-verified `no_orthodox_cover_q47`, `q51`, `q59`, `q63`, and `q67` (composing $Q_{67}$ `EE` directly with `Q67Orthodox.no_q67_ee_candidate`).

Running [lean/check_q74.sh](lean/check_q74.sh) builds all 16 modules cleanly from scratch in ~2.8 min wall-clock and checks the transitive axiom dependencies of every theorem against the three permitted axioms. [test_lean_q74_equivalence.py](code/frame/test_lean_q74_equivalence.py) cross-checks the executable Lean predicates against Python on 501,534 evaluations by default. This covers every canonical admissible case at orders 14, 15, 16, 18, 19, 20, and 23, every canonical admissible square case on the ten production boards, and 2,000 stratified nonsquare cases per production board. Use `--full` to compare all 6,090,216 evaluations.

---

### First paper: $Q_{35}$ and certified values through $n = 46$

- **Paper:** [paper/queen-domination.pdf](paper/queen-domination.pdf) ([LaTeX](paper/queen-domination.tex) · [Hexagon](https://hexagonmath.org/2611.00830v1)).
- **Theorem 1.1 ($\gamma(Q_{35}) = i(Q_{35}) = 19$):** 128,941 cases across 5,050 canonical frames; 128,356 plain SAT refutations and 585 zero-deficit cases with residual symmetry breaking (508 whole + 77 split into 1,755 cubes; 130,111 DRAT-verified formulas, 53.1 + 27.6 CPU-h, ~232 GB DRAT). Corollary 1.2 shows 35 is the smallest odd $n > 15$ with $\gamma(Q_n) = \lceil n/2 \rceil + 1$.
- **Theorem 1.3 ($\gamma(Q_{40}) = 21, \gamma(Q_{42}) = 22, \gamma(Q_{44}) = 23, \gamma(Q_{46}) = 24$):** First certified proofs (confirming Neuhaus's uncertified IP claims): 24,871 / 29,447 / 34,854 / 40,728 plain DRAT-verified cases, independently rebuilt with a Burnside check (`code/frame/final_check40.py`). Upper bounds from SAT search ($Q_{40}, Q_{42}, Q_{46}$) and Neuhaus's $Q_{43}$ 22-set plus corner ($Q_{44}$, `data/frame/neuhaus/`, CC BY 4.0).
- **Theorem 1.4 (independent confirmations):** Frame-method DRAT proofs of $\gamma(Q_{26}) = 14$, $\gamma(Q_{28}) = 15$, $\gamma(Q_{32}) = 17$, $\gamma(Q_{34}) = 18$, $\gamma(Q_{36}) = 19$, plus a completely independent two-stage line-relaxation DRAT proof for $Q_{26}$ (10,888 survivors) and $Q_{28}$ (118,765 survivors) with full certificate replay (`data/replay/`).
- **Lean 4 formalisation (`lean/`):** The Mathlib development ([lean/README.md](lean/README.md)) formalises Layer 1 of the $Q_{35}$ frame reduction (identities (F)/(V)/(H), covering proposition, semantic soundness, residual symmetry breaking, exact case lists for $n = 32, 35$, and upper bounds), and the standalone pure-core suite ([lean/check_q74.sh](lean/check_q74.sh)) formalises all four pre-SAT pruning layers for $Q_{47}\text{–}Q_{74}$ — all using only `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, no `native_decide`). Layer 2 (CNF encoding in Python and DRAT proof checking) lies outside Lean.
- **Kissat cross-check (`code/xcheck35/`):** Independent case enumeration and encoding (sorting networks, product AMO, no symmetry breaking) solved with Kissat 4.0.4 across all 585 hard $Q_{35}$ cases (795 UNSAT leaves, 76.5 CPU-h), a 2,200-case sample, and small-$n$ controls; zero disagreements.

#### Prior work, external review, and residual risks

- **Prior work on even confirmations:** *Hint and Conquer: New Queen Domination Numbers by SAT Solving* (Oct 2026, [preprint](https://github.com/TahaRostami/Gamma/blob/hint-and-conquer/doc.pdf)) first established DRAT-certified values for even $n \le 38$ and introduced the box split with counting hints used here. S. Neuhaus's 2009 dissertation ([kups.ub.uni-koeln.de/2916](https://kups.ub.uni-koeln.de/2916/)) claimed them earlier via uncertified IP. [github.com/jkolantree/BSC](https://github.com/jkolantree/BSC) (Aug 2026) contains a Lean 4 proof of $\gamma(Q_{26}) = 14$ (not built or checked here). An earlier version of this repository wrongly presented $Q_{26}$ and $Q_{28}$ as new; this was corrected.
- **External AI review:** ChatGPT Pro independently regenerated and hash-matched all 15 base formulas and 4,128 stage-1 certificate cubes for $Q_{26}/Q_{28}$ and found three defects, all fixed (resume validation in `code/cert_stage1.py` with regression tests in `code/test_resume.py`; GCC 14 `-D_DEFAULT_SOURCE` flag for `drat-trim`; noting the $n = 3, 11$ exceptions in the paper). A subsequent external review of commit `a1656b0` found a faulty modulo-4 inference in the earlier $Q_{67}$ `EE` orthodox exclusion (`q67_orthodox_exclusion.py` and Proposition 3.2 of `paper/q74-domination.tex`) and supplied an independent SAT refutation. That step was completely replaced by BOTH a formal Lean 4 proof of the exact `576 < 578` contradiction ([Q67Orthodox.lean](lean/QueenDom/Q67Orthodox.lean)) AND an independent DRAT-verified 28-queen SAT certificate ([q67_orthodox_exclusion.py](code/frame/q67_orthodox_exclusion.py)), together with exhaustive positive-control regression tests ([test_q67_orthodox_exclusion.py](code/frame/test_q67_orthodox_exclusion.py)); we subsequently extended pure Lean 4 core verification to all four pre-SAT mathematical pruning layers across $Q_{47}\text{–}Q_{74}$ ([lean/check_q74.sh](lean/check_q74.sh)). All 320,651 downstream $Q_{67}$ SAT leaves remained valid and byte-identical.
- **Main residual risks:** bugs in the unformalised Layer 2 Python CNF encoders or symmetry-canonicalisation drivers (mitigated by Lean-to-Python predicate cross-checks in [test_lean_q74_equivalence.py](code/frame/test_lean_q74_equivalence.py), positive controls, exact small-$n$ agreement, and full DRAT refutations of small boards such as $Q_{14}, Q_{15}, Q_{16}$), or bugs in `drat-trim`. No independent human review has been recorded.

<details>
<summary><strong>Repository layout &amp; <code>scripts/verify.py</code> step breakdown</strong></summary>

### Top-level layout

- `paper/` contains the four manuscripts and their LaTeX sources.
- `code/frame/`: Frame-method enumerators, SAT encoders, batch/Modal drivers, closeout auditors, soundness tests, release builders, and standalone replay verifiers (`replay_q{47,51,59,63,66,67,68,70,72,74}_archive.py`). Original $Q_{35}$ `enc.py`/`geom.py` match [revision bc37cb0](https://github.com/jasondavies/queen-domination/tree/bc37cb0a1c0d1f70ba93fe1c6c7eb04d6773e25e/code/frame) and [SHA256SUMS_code_n35run.txt](data/frame/SHA256SUMS_code_n35run.txt); `PROOFS.md` holds the frame proof notes.
- `code/xcheck35/`: Independent Kissat cross-check for $Q_{35}$.
- `code/`: Two-stage line-relaxation C/Python pipeline for $Q_{26}/Q_{28}$ (`stage1.c`, `stage1_v.c`, `place.c`, `sat_place.py`, `refcheck.py`, `cert_stage1.py`, `certify_all.py`, `check_upper.py`), plus Modal drivers (`modal_q{47,51,59,63,67}_frame.py`).
- `lean/`: Lean 4 formalisation of Layer 1 (`lean/README.md`, `lean/AXIOMS.txt`).
- `data/frame/`: Portable releases (`q{47,51,59,63,66,67,68,70,72,74}_release/`), witnesses (`q*_independent_*.json`, `q*_*.json`), closeout audits (`q*_closeout.json`), $Q_{26}\text{–}Q_{46}$ `.jsonl.xz` ledgers, `validation/`, and `neuhaus/appendix_01_q43_01cover.txt`.
- `data/n26/`, `data/n28/`, `data/replay/`, `data/xcheck35/`: Line-relaxation ledgers, `--certify-all` replay records, and $Q_{35}$ Kissat cross-check records.
- `scripts/`: `verify_half_bound.py`, `verify.py`, `tamper.py`, `make_claims_tex.py`, `get_tools.sh`.

### Default steps in `scripts/verify.py`

- **build:** compiles the four C programs and builds pinned CaDiCaL and `drat-trim` in `tools/`.
- **small / referee:** full C pipeline and independent SAT cross-checks for $n \le 18$, stage-1 DRAT certificates for $n = 16, 18$, positive encoder checks, and `code/test_resume.py`.
- **records / sample / records28 / sample28 / replay:** SHA-256 manifest checks, seeded reruns, and full `--certify-all` comparison for $Q_{26}$ (3,360 parts; 10,888 survivors; 1,528 cubes) and $Q_{28}$ (16,800 parts; 118,765 survivors; 2,600 cubes).
- **frame / framesample / frametests / leandata / xcheck:** rebuilds $L(35,18)$ from first principles, checks all DRAT records for $n \in \{26,28,32,34,35,36,40,42,44,46\}$, re-hashes sampled CNFs (all 130,111 with `--frame-rehash-all`), re-solves sampled cases with CaDiCaL + `drat-trim`, runs identity/waste/SBP/validation suites, checks Lean case-list equality, and verifies all 809 + 2,200 Kissat cross-check CNFs.
- **upper / tamper / paper (+ optional `--lean`):** verifies all upper-bound placements through $Q_{46}$, runs 15 negative tamper tests (`scripts/tamper.py`), and checks byte-identical PDF reproduction against [claims.json](claims.json).

</details>

---

## Authorship and AI disclosure

Author: Jason Davies.

- **Half-board manuscript.** The GPT-6.2-Astra model in OpenAI Codex assisted with the arguments, placement searches, verification programs and manuscript preparation under the author’s direction. Other AI systems, including Claude Opus 5.5 in Claude Code, refereed the manuscript line by line and contributed to the Lean formalisation. No independent human expert has reviewed the work.
- **Q₃₅ paper:** AI systems produced the mathematics, code, Lean formalisation, and manuscript (Claude Opus 5.5, via Claude Code, under the author's direction). The frame/deficit case split was first proposed in an earlier uncertified attempt by Claude Fable 5.2 (Claude for web), then re-derived, proved, and reimplemented here. An independent AI referee wrote the SAT-based checks and stage-1 certificate; ChatGPT Pro performed the external code review noted above. The initial AI literature search missed *Hint and Conquer* and Neuhaus, causing an early version to present $Q_{26}$ and $Q_{28}$ as new; this was corrected.
- **Q₄₇ and Q₅₁–Q₇₄ papers:** AI systems assisted in drafting, designing and implementing the arithmetic/moment reductions, SAT encoders, verification software, and computational audits under the author's direction (see the implementation paragraphs of [paper/q47-domination.pdf](paper/q47-domination.pdf) and [paper/q74-domination.pdf](paper/q74-domination.pdf)).

## License

[Apache License 2.0](LICENSE), except for the [Neuhaus coordinate file](data/frame/neuhaus/appendix_01_q43_01cover.txt) and the [adapted Q124 placement](data/frame/q124_63.json), which are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). CaDiCaL, `drat-trim`, and Kissat are separate tools under the MIT licence; Lean sources use Mathlib (Apache 2.0).
