# Queen domination numbers up to n = 66

Computer-assisted, DRAT-certified proofs determining the domination and independent domination numbers of the queen's graph $Q_n$ for all previously open boards through **$n = 66$** (leaving **$n = 67$** as the smallest open board):

- **$\gamma(Q_{35}) = i(Q_{35}) = 19$** and certified values through $n = 46$ ([first paper](paper/queen-domination.pdf) · [LaTeX](paper/queen-domination.tex) · [OEIS A075458](https://oeis.org/A075458))
- **$\gamma(Q_{47}) = i(Q_{47}) = 25$** ([follow-up paper](paper/q47-domination.pdf) · [LaTeX](paper/q47-domination.tex))
- **$\gamma(Q_{51}) = i(Q_{51}) = 27$**, **$\gamma(Q_{59}) = i(Q_{59}) = 31$**, **$\gamma(Q_{63}) = i(Q_{63}) = 33$**, and **$\gamma(Q_{66}) = i(Q_{66}) = 34$** (follow-up computations using optimised frame pipelines)

Combined with Đukić's $\gamma(Q_{48}) = 25$ ([Zenodo](https://doi.org/10.5281/zenodo.24537290)), Östergård and Weakley's odd values ([EJC](https://doi.org/10.37236/1573)), Neuhaus's odd constructions ([dissertation](https://kups.ub.uni-koeln.de/2916/)), and E. Chan's even boards from $Q_{50}$ through $Q_{64}$ ([paper](https://hexagonmath.org/pdf/2611.01169v1)), this determines $\gamma(Q_n)$ for every **$n \le 66$**.

## Summary of certified results

| Board | Result | Upper-bound witness | Canonical roots | Arith. excluded | SAT leaves | Selected CPU | Portable release |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| **$Q_{66}$** | $\gamma = i = 34$ | [34-set](data/frame/q66_independent_34.json) (mono. indep.) | 29,412 | 17,265 | 12,162 | 2.54 h | [q66_release](data/frame/q66_release/README.md) (913 KB) |
| **$Q_{63}$** | $\gamma = i = 33$ | [33-set](data/frame/q63_independent_33.json) (sym. indep.) | 224,181 | 21,828 | 249,102 | 238.46 h | [q63_release](data/frame/q63_release/README.md) (17.3 MB) |
| **$Q_{59}$** | $\gamma = i = 31$ | [31-set](data/frame/q59_independent_31.json) (sym. indep.) | 178,255 | 17,104 | 198,678 | 178.81 h | [q59_release](data/frame/q59_release/README.md) (13.8 MB) |
| **$Q_{51}$** | $\gamma = i = 27$ | [27-set](data/frame/q51_independent_27.json) (sym. indep.) | 107,902 | 0 | 135,652 | 130.80 h | [q51_release](data/frame/q51_release/README.md) (9.8 MB) |
| **$Q_{47}$** | $\gamma = i = 25$ | [25-set](data/frame/q47_independent_25.json) · [24+1](data/frame/q47_24_one_hole.json) | 91,017 | 199 | 128,145 | ~280 h | [q47_release](data/frame/q47_release/README.md) (+ 3,203 core) |
| **$Q_{40}\text{–}Q_{46}$** | $\gamma = \frac{n}{2} + 1$ | [q40](data/frame/q40_21.json)–[q46](data/frame/q46_24.json) | 24,871–40,728 | 0 | 1 per root | — | `scripts/verify.py` |
| **$Q_{35}$** | $\gamma = i = 19$ | [q35_19](data/frame/q35_19.json) · OW 19-set | 128,941 | 0 | 130,111 | 80.7 h | `scripts/verify.py` + `lean/` |
| **$Q_{26}\text{–}Q_{36}$** (even) | $\gamma = \frac{n}{2} + 1$ | [check_upper.py](code/check_upper.py) · `data/frame/` | — | — | DRAT + 2-stage | — | `scripts/verify.py` (confirmations) |

## Quick start: verify from a clean checkout

Requires Python 3.11+ (3.12 for `scripts/verify.py`), `zstd`, and a C/C++ toolchain. From the repository root, install dependencies and build the pinned CaDiCaL (rel-3.1.0) and `drat-trim` (`2e3b2dc`) binaries:

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
sh scripts/get_tools.sh
```

### Verify portable releases ($Q_{47}, Q_{51}, Q_{59}, Q_{63}, Q_{66}$)

Each release has an identical standalone verifier (`code/frame/replay_q<N>_archive.py`) and its own detailed verification guide under `data/frame/q<N>_release/README.md`:

```sh
# Quick structural check (~2 s for Q66, ~7-20 s for Q47-Q63):
# checks upper-bound witness, moment exclusions, complete census,
# arithmetic exclusions, symmetry references, and exact cube partitions.
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst --index-only

# Full SAT + DRAT replay (rebuilds every CNF, checks SHA-256, runs CaDiCaL + drat-trim;
# resumable via --record; ~20 min on 8 cores for Q66, ~16-35 h for Q47-Q63):
.venv/bin/python code/frame/replay_q66_archive.py data/frame/q66_release/proof-index.jsonl.zst \
  --regenerate --workers 8 --record build/q66-replay.jsonl
```

Replace `66` with `47`, `51`, `59`, or `63` for the corresponding board. Add `--case ml,mr,mb,mt,dR,dC,dT,dS` (and optionally `--cube <bits>`) to replay a single frame or leaf. For $Q_{47}$, `--certificates-only` also replays all 3,402 core and arithmetic leaves in 166 representatives.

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

## Proof architecture ($Q_{47}\text{–}Q_{66}$)

All boards use the **frame method**: split any hypothetical dominating set by the bounding box of its outermost empty rows and columns (the *frame*) and by the four line-family deficits $(d_R, d_C, d_T, d_S)$, then eliminate every surviving 8-tuple via exact counting identities, diagonal moments, and DRAT-verified SAT refutations.

### $Q_{66}$ ($\gamma = i = 34$, 1 December 2026)

- **Witness.** 33 monochromatic independent off-diagonal queens on $\{0, 2, \dots, 64\}^2$ plus $(65, 65)$ ([q66_independent_34.json](data/frame/q66_independent_34.json)).
- **Lower bound (no orthodox assumption).**
  1. *Tightened even census* ([even_census.py](code/frame/even_census.py)): of 151,793 admissible 8-tuples on canonical frames, distinct-missing-diagonal / corner-capacity bounds remove 122,210 (80.5%), and 8-parameter symmetry maps 171 cases to **29,412** canonical representatives.
  2. *Arithmetic colour-parity exclusions* ([even_enc_opt.py](code/frame/even_enc_opt.py)): **17,265** representatives have empty colour-perimeter split sets (e.g. odd max-span non-square frames on $n = 4m + 2$ forcing $2z_0 = 33$) and close with zero SAT calls.
  3. *Odd-line monochromatic moment exclusion* ([even_monochromatic_moments.py](code/frame/even_monochromatic_moments.py), independently cross-checked in [check_q66_closeout.py](code/frame/check_q66_closeout.py)): exact 1st+2nd integer diagonal-moment identities rule out all 33-queen covers occupying $\mathrm{oR} = \mathrm{oC} = \{1, 3, \dots, 65\}$ (Weakley's $Q_{30}$ shape; the enumerator recovers Weakley's unique $Q_{30}$ key and matches direct SAT on $Q_6\text{–}Q_{26}$).
  4. *SAT closeout:* the remaining **12,147** roots close via **12,162** DRAT-verified leaves (`10,068` `frame-even`, `2,089` `colour-even`, `5` `colour-even-no-odd-perm` on `(0,1,0,1,0,0,dT,dS)` `d11`; max depth `dL0`) in **2.54 selected CPU-hours** (`1.65 h` solve + `0.89 h` check; `7.17 GB` DRAT) on a single local machine.
- **Details & soundness:** [Q₆₆ release guide](data/frame/q66_release/README.md) · [test_even_enc_opt.py](code/frame/test_even_enc_opt.py) (25 positive covers including Weakley's $Q_{30}$, plus full DRAT refutations of $Q_{14}$ and $Q_{16}$) · [q66_closeout.json](data/frame/q66_closeout.json).

### $Q_{59}$ and $Q_{63}$ ($\gamma = i = 31, 33$, 30 Nov – 1 Dec 2026)

- **Witnesses.** Centrally symmetric, monochromatic independent placements: 31 queens on $[1..57]^2$ for $Q_{59}$ ([q59_independent_31.json](data/frame/q59_independent_31.json)) and 32 even-line queens plus $(31, 31)$ for $Q_{63}$ ([q63_independent_33.json](data/frame/q63_independent_33.json)).
- **Lower bound.** Both use the same pinned encoder pipeline ([odd_enc_q59.py](code/frame/odd_enc_q59.py) + [odd_diag_repeats.py](code/frame/odd_diag_repeats.py), validated in [test_odd_enc_q59.py](code/frame/test_odd_enc_q59.py) on 187 positive covers and full DRAT refutation of $Q_{15}$):
  1. *Global orthodox exclusion:* two independent diagonal-moment enumerators ([odd_orthodox_moments.py](code/frame/odd_orthodox_moments.py) and [check_q51_orthodox_independent.py](code/frame/check_q51_orthodox_independent.py)) find zero compatible moment keys across all six profiles (`EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`), restricting every remaining cover to nonorthodox colour splits ($z_0 \in \{k-1, k, k+1\}$).
  2. *Tightened census* ([odd_census.py](code/frame/odd_census.py)): reduces 849,031 → **178,255** canonical roots ($Q_{59}$, 11,520 symmetry refs) and 1,082,432 → **224,181** canonical roots ($Q_{63}$, 13,690 symmetry refs).
  3. *Arithmetic + SAT closeout:* `is_colour_arith_excluded` removes **17,104** ($Q_{59}$) and **21,828** ($Q_{63}$) non-square `d4` roots with zero SAT calls. Sound `atmost`-only `ITotalizer` base counters, colour-split square profile + forced corner-waste bounds, collapsed `d0` branches, 4-way box-diagonal splitting (`d00..d11`), and diagonal-repeat bounds (`colour-q59-diagrep` on 3 / 5 `d11` leaves) close all remaining roots in **178.81 CPU-h** ($Q_{59}$, 198,678 leaves) and **238.46 CPU-h** ($Q_{63}$, 249,102 leaves)—less CPU than $Q_{47}$ despite 2.28× more canonical roots.
- **Details:** [Q₅₉ release guide](data/frame/q59_release/README.md) ([q59_closeout.json](data/frame/q59_closeout.json)) · [Q₆₃ release guide](data/frame/q63_release/README.md) ([q63_closeout.json](data/frame/q63_closeout.json)).

### $Q_{51}$ ($\gamma = i = 27$, 30 November 2026)

- **Witness.** Centrally symmetric independent 27-queen placement ([q51_independent_27.json](data/frame/q51_independent_27.json)).
- **Lower bound.** Uses the same two independent global orthodox moment exclusions and tightened census (497,201 → **107,902** canonical roots + 7,914 symmetry refs), closed by **135,652** DRAT-verified leaves (max depth 5; **130.80 selected CPU-h**) using two uniform encodings (`colour-opt`: 62,402; `frame-opt`: 73,250) in [odd_enc_opt.py](code/frame/odd_enc_opt.py) (validated by [test_odd_enc_opt.py](code/frame/test_odd_enc_opt.py)).
- **Details:** [Q₅₁ release guide](data/frame/q51_release/README.md) · [q51_closeout.json](data/frame/q51_closeout.json).

### $Q_{47}$ ($\gamma = i = 25$, 27 November 2026)

- **Paper:** [paper/q47-domination.pdf](paper/q47-domination.pdf) ([LaTeX](paper/q47-domination.tex)).
- **Witnesses.** 24 queens with one hole at `(7, 46)` plus one queen there ([q47_24_one_hole.json](data/frame/q47_24_one_hole.json)) and Östergård–Weakley's independent 25-queen placement ([q47_independent_25.json](data/frame/q47_independent_25.json)).
- **Lower bound.** Margin bounds ([odd_margin_bounds.py](code/frame/odd_margin_bounds.py)) reduce 369,412 cases to 98,114 survivors (**91,017** canonical representatives). The published index contains **131,547** leaves across six rules: `frame` (126,101), `colour` (1,982), `legacy` (62), `core` (3,203 reusing 1,527 DRAT certificates), `axis` (182 parity-profile exclusions), and `mixed-moments` (17). An independent enumerator ([check_q47_orthodox_enumeration.py](code/frame/check_q47_orthodox_enumeration.py)) checks the orthodox exclusion, and [check_q47_terminal_enumeration.py](code/frame/check_q47_terminal_enumeration.py) checks all 15 original terminal moment branches without SAT.
- **Details:** [Q₄₇ release guide](data/frame/q47_release/README.md) · [q47_closeout.json](data/frame/q47_closeout.json).

---

## First paper: $Q_{35}$ and certified values through $n = 46$

- **Paper:** [paper/queen-domination.pdf](paper/queen-domination.pdf) ([LaTeX](paper/queen-domination.tex)).
- **Theorem 1.1 ($\gamma(Q_{35}) = i(Q_{35}) = 19$):** 128,941 cases across 5,050 canonical frames; 128,356 plain SAT refutations and 585 zero-deficit cases with residual symmetry breaking (508 whole + 77 split into 1,755 cubes; 130,111 DRAT-verified formulas, 53.1 + 27.6 CPU-h, ~232 GB DRAT). Corollary 1.2 shows 35 is the smallest odd $n > 15$ with $\gamma(Q_n) = \lceil n/2 \rceil + 1$.
- **Theorem 1.3 ($\gamma(Q_{40}) = 21, \gamma(Q_{42}) = 22, \gamma(Q_{44}) = 23, \gamma(Q_{46}) = 24$):** First certified proofs (confirming Neuhaus's uncertified IP claims): 24,871 / 29,447 / 34,854 / 40,728 plain DRAT-verified cases, independently rebuilt with a Burnside check (`code/frame/final_check40.py`). Upper bounds from SAT search ($Q_{40}, Q_{42}, Q_{46}$) and Neuhaus's $Q_{43}$ 22-set plus corner ($Q_{44}$, `data/frame/neuhaus/`, CC BY 4.0).
- **Theorem 1.4 (independent confirmations):** Frame-method DRAT proofs of $\gamma(Q_{26}) = 14$, $\gamma(Q_{28}) = 15$, $\gamma(Q_{32}) = 17$, $\gamma(Q_{34}) = 18$, $\gamma(Q_{36}) = 19$, plus a completely independent two-stage line-relaxation DRAT proof for $Q_{26}$ (10,888 survivors) and $Q_{28}$ (118,765 survivors) with full certificate replay (`data/replay/`).
- **Lean 4 formalisation (`lean/`):** Formalises Layer 1 of the frame reduction (identities (F)/(V)/(H), covering proposition, semantic soundness, residual symmetry breaking, exact case lists for $n = 32, 35$, and upper bounds) using only `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, no `native_decide`). Layer 2 (CNF encoding in `enc.py`, DRAT checking, and the post-Q₃₅ odd/even reductions) lies outside Lean.
- **Kissat cross-check (`code/xcheck35/`):** Independent case enumeration and encoding (sorting networks, product AMO, no symmetry breaking) solved with Kissat 4.0.4 across all 585 hard $Q_{35}$ cases (795 UNSAT leaves, 76.5 CPU-h), a 2,200-case sample, and small-$n$ controls; zero disagreements.

### Prior work, external review, and residual risks

- **Prior work on even confirmations:** *Hint and Conquer: New Queen Domination Numbers by SAT Solving* (Oct 2026, [preprint](https://github.com/TahaRostami/Gamma/blob/hint-and-conquer/doc.pdf)) first established DRAT-certified values for even $n \le 38$ and introduced the box split with counting hints used here. S. Neuhaus's 2009 dissertation ([kups.ub.uni-koeln.de/2916](https://kups.ub.uni-koeln.de/2916/)) claimed them earlier via uncertified IP. [github.com/jkolantree/BSC](https://github.com/jkolantree/BSC) (Aug 2026) contains a Lean 4 proof of $\gamma(Q_{26}) = 14$ (not built or checked here). An earlier version of this repository wrongly presented $Q_{26}$ and $Q_{28}$ as new; this was corrected.
- **External AI review:** ChatGPT Pro independently regenerated and hash-matched all 15 base formulas and 4,128 stage-1 certificate cubes for $Q_{26}/Q_{28}$ and found three defects, all fixed (resume validation in `code/cert_stage1.py` with regression tests in `code/test_resume.py`; GCC 14 `-D_DEFAULT_SOURCE` flag for `drat-trim`; noting the $n = 3, 11$ exceptions in the paper).
- **Main residual risks:** bugs in the unformalised Python encoders or arithmetic enumerators (mitigated by positive controls, exact small-$n$ agreement, independent dual enumerators for moment exclusions, and full DRAT refutations of small boards such as $Q_{14}, Q_{15}, Q_{16}$), bugs in `drat-trim`, or errors in unformalised hand proofs. No independent human review has been recorded.

<details>
<summary><strong>Repository layout &amp; <code>scripts/verify.py</code> step breakdown</strong></summary>

### Top-level layout

- `paper/`: Manuscripts and LaTeX sources (`queen-domination.{pdf,tex}`, `q47-domination.{pdf,tex}`).
- `code/frame/`: Frame-method enumerators, SAT encoders, batch/Modal drivers, closeout auditors, soundness tests, release builders, and standalone replay verifiers (`replay_q{47,51,59,63,66}_archive.py`). Original $Q_{35}$ `enc.py`/`geom.py` match [revision bc37cb0](https://github.com/jasondavies/queen-domination/tree/bc37cb0a1c0d1f70ba93fe1c6c7eb04d6773e25e/code/frame) and [SHA256SUMS_code_n35run.txt](data/frame/SHA256SUMS_code_n35run.txt); `PROOFS.md` holds the frame proof notes.
- `code/xcheck35/`: Independent Kissat cross-check for $Q_{35}$.
- `code/`: Two-stage line-relaxation C/Python pipeline for $Q_{26}/Q_{28}$ (`stage1.c`, `stage1_v.c`, `place.c`, `sat_place.py`, `refcheck.py`, `cert_stage1.py`, `certify_all.py`, `check_upper.py`), plus Modal drivers (`modal_q{47,51,59,63}_frame.py`).
- `lean/`: Lean 4 formalisation of Layer 1 (`lean/README.md`, `lean/AXIOMS.txt`).
- `data/frame/`: Portable releases (`q{47,51,59,63,66}_release/`), witnesses (`q*_independent_*.json`, `q*_*.json`), closeout audits (`q*_closeout.json`), $Q_{26}\text{–}Q_{46}$ `.jsonl.xz` ledgers, `validation/`, and `neuhaus/appendix_01_q43_01cover.txt`.
- `data/n26/`, `data/n28/`, `data/replay/`, `data/xcheck35/`: Line-relaxation ledgers, `--certify-all` replay records, and $Q_{35}$ Kissat cross-check records.
- `scripts/`: `verify.py`, `tamper.py`, `make_claims_tex.py`, `get_tools.sh`.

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

- **Q₃₅ paper:** AI systems produced the mathematics, code, Lean formalisation, and manuscript (Claude Opus 5.5, via Claude Code, under the author's direction). The frame/deficit case split was first proposed in an earlier uncertified attempt by Claude Fable 5.2 (Claude for web), then re-derived, proved, and reimplemented here. An independent AI referee wrote the SAT-based checks and stage-1 certificate; ChatGPT Pro performed the external code review noted above. The initial AI literature search missed *Hint and Conquer* and Neuhaus, causing an early version to present $Q_{26}$ and $Q_{28}$ as new; this was corrected.
- **Q₄₇ paper and Q₅₁–Q₆₆ follow-ups:** AI systems assisted in drafting, designing and implementing the arithmetic/moment reductions, SAT encoders, verification software, and computational audits under the author's direction (see the implementation paragraph of [paper/q47-domination.pdf](paper/q47-domination.pdf) for the $Q_{47}$ disclosure).

## License

[Apache License 2.0](LICENSE), except `data/frame/neuhaus/appendix_01_q43_01cover.txt` (CC BY 4.0). CaDiCaL, `drat-trim`, and Kissat are separate tools under the MIT licence; Lean sources use Mathlib (Apache 2.0).
