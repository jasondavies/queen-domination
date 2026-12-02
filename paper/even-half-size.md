# Which even boards can be dominated by half their order?

Write $Q_n$ for the $n\times n$ queen's graph. A half-size cover consists
of $n/2$ queens and *monochromatic* means that all queens occupy squares
of one checkerboard colour. The general perimeter bound gives
$\gamma(Q_n)\ge n/2$ for every positive even $n$.

**Theorem 1.** A positive even board has a monochromatic half-size cover
if and only if its order is one of
$$2,\ 4,\ 6,\ 10,\ 12,\ 18,\ 30,\ 130,\ 238.$$

**Theorem 2.** For every positive $n\equiv6\pmod8$,
$$\gamma(Q_n)=n/2\quad\Longleftrightarrow\quad n\in\{6,30,238\}.$$
This statement allows queens on both colours. Every half-size cover in this
residue class is monochromatic and contains an attacking pair. In
particular $i(Q_n)\ge n/2+1$ for every positive $n\equiv6\pmod8$.

## The construction at 238

The [119 coordinates](../data/frame/q238_119.json) are zero-based column
and row pairs. They occupy the 119 odd columns and rows exactly once each.
They have 119 distinct differences and 118 distinct sums. Exactly two
queens, $(153,203)$ and $(181,175)$, share the sum diagonal 356. The
[standalone verifier](../code/frame/check_q238_witness.py) checks each of
the 56,644 squares against the coordinates using the ordinary queen moves.
This establishes the upper bound independently of the search that found it.

The search used Weakley's coordinates (subtract 118 from each board index)
and his unique arithmetic profile $(k,e,d)=(119,69,1)$. The difference
labels are $-48,-44,\ldots,48$ and $-186,-182,\ldots,186$. The sum labels
are $-46,-42,\ldots,46$ and $-184,-180,\ldots,184$, together with one
extra occurrence each of 118 and 120. We fixed eleven queens so the
remaining line demands were symmetric about zero, then completed the
placement with 54 pairs $(x,y),(-x,-y)$. The pairs can be selected as an
exact cover of the remaining absolute line labels. An independent
construction begins with the corner $(0,0)$ and a permutation of the odd
rows and columns. Nine of the 119 permutation queens are fixed. The
remaining 110 form 55 pairs about $(119,119)$. This gives a dominating set
of 120 queens with all row, column and diagonal labels distinct in each
family. [Independent witness](../data/frame/q238_independent_120.json) ·
[Reconstruction of both placements](../code/frame/construct_q238.py)

To speed up the matching, translate the origin to $(h,g)$. For each queen
write $u=|y-x-g+h|$ and $v=|x+y-g-h|$. Then
$\max(u,v)=|x-h|+|y-g|$. Within each diagonal residue group choose a common
median $m$ of the required $u$ and $v$ values. The quantity
$$m+(u-m)_++(v-m)_+-\max(u,v)$$
is nonnegative. Its sum over the remaining queens is known before the
matching is chosen. The first three terms depend only on the diagonal
multisets, and the last term sums to the known orthogonal distances.
Different origins give several exact integer constraints on the same pairs.

Deleting row and column zero from the 119-queen placement and shifting
its coordinates by $(-1,-1)$ gives a cover of $Q_{237}$. Adding $(238,238)$
to the original 119 queens
gives a cover of $Q_{239}$. The known lower bound $\lceil n/2\rceil$ applies
at all three orders. Hence
$$\gamma(Q_{237})=119,\qquad\gamma(Q_{238})=119,\qquad
  \gamma(Q_{239})=120.$$
[Weakley, Theorem 2 and Proposition 15](https://doi.org/10.37236/10617)

## Proof of Theorem 1

An orthodox cover occupies every row of one parity and every column of
one parity. Weakley's Proposition 13 proves that a monochromatic half-size
cover on an even board is orthodox. His Theorem 17 settles $4\mid n$,
with precisely $4$ and $12$ admitting such covers. Kong's Theorem 2.3
bounds the size of an orthodox cover below by a quantity strictly larger
than $n/2$ for $n\ge400001$. This leaves only $n=2k\le400000$ with
$k$ odd. The one-queen board of order two is immediate.
[Weakley](https://doi.org/10.37236/10617) · [Kong](https://arxiv.org/html/2609.01513v2)

For odd $k>1$, Weakley's Theorem 18 requires odd integers $1\le d,e\le k$
satisfying
$$d^2+(k-1)e^2=k(k^2+2)/3.$$
The occupied orthogonal labels in his standard orientation are exactly
$2-k,4-k,\ldots,k$, once on each axis. For each of the two radii
$r=k-e,k+e$, the required difference labels run from $2-r$ to $r-2$
in steps of four, and the required sums run from $4-r$ to $r-4$ in
steps of four. The excess sum occurrence in each group is the member
of $\{k-d,k+d\}$ congruent to $r$ modulo four. Since
both queen coordinates are odd, the difference and sum at a single
queen belong to the same group.

The [finite checker](../code/frame/check_even_monochromatic_orders.py)
enumerates every candidate using integer square roots. There are 57.
For each candidate the four multisets above specify the total weight
available on all occupied lines, counting multiplicities. On each regular
queen the sum of its two orthogonal and two diagonal weights is at least
$10^6$. This uses Kong's piecewise-linear weights, scaled to contain the
board and the regular diagonal indices of the group. After reflection and
interchange of axes the two normalized distances satisfy $0\le y\le x$.
The pointwise inequality is affine between consecutive knot lines for
$x,y,x-y,x+y$. The checker tests all vertices of this subdivision using
rational arithmetic, then rounds each individual line weight upwards.
For each of the two excess sum slots it bounds the cost of the other
three lines separately by minimizing over all legal squares on that sum.
These lower bounds also apply when an excess slot duplicates a regular sum.
A candidate is excluded whenever the available weight is smaller than the
sum of the resulting per-queen lower bounds.
[Kong, Lemma 5.1 and Appendix A](https://arxiv.org/html/2609.01513v2)

At order 870, a separate [integer certificate](../data/frame/q870_monochromatic_line_weights.txt)
gives nonnegative weight at every permissible square and total available
weight $-22547$. After the weight exclusions the surviving orders are
$6,10,18,30,38,130,238$. At order 38 the sole candidate has $d=e$, so a
cover would be independent, contradicting Weakley's Proposition 19.
Weakley gives constructions for every remaining order below 238, and the
placement above supplies the last one. This proves Theorem 1.
[Weakley, Propositions 19 and 21](https://doi.org/10.37236/10617)

## Proof of Theorem 2

For $n\equiv6\pmod8$ and $n\ge96$, Neuhaus proves that every half-size
cover is orthodox. With exactly $n/2$ queens, hitting every row of one
parity uses all the queens, and hitting every column of one parity does
the same. All queens therefore have the same checkerboard colour.
Theorem 1 leaves exactly 238 in this range. Since Weakley's Proposition
19 excludes an independent monochromatic half-size cover for every
$n$ except 2 and 10, this also gives $i(Q_{238})\ge120$. The independent
witness above attains the bound. Thus $i(Q_{238})=120$.
[Neuhaus, Satz 4.25](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=111) · [Weakley](https://doi.org/10.37236/10617)

Through order 74 the exact ordinary domination numbers give half-size
covers in this residue class only at 6 and 30. The [finite extension
of Neuhaus's argument](neuhaus-mod6-gaps.md) handles the intervening
orders 78, 86 and 94. The published independent upper bounds then give
$\gamma(Q_{78})=i(Q_{78})=40$, $\gamma(Q_{86})=i(Q_{86})=44$,
and $\gamma(Q_{94})=i(Q_{94})=48$. This exhausts the residue class.
[Results through 74](../README.md) · [Weakley, Proposition 21](https://doi.org/10.37236/10617)

For the independent bound it remains to examine the three orders at
which ordinary equality holds. Weakley gives $i(Q_6)=4$, and the argument
above gives $i(Q_{238})=120$. At order 30 any independent 15-queen cover
would have distinct labels in all four line families. The frame census
has 625 canonical cases with these deficits. For a nonsquare frame its
longer span is $2\pmod4$ by the [empty-column identity](even-frame-interpolation.md).
Only 161 cases remain. Rebuilding each SAT instance and checking its
unsatisfiability proof gives $i(Q_{30})\ge16$, and Weakley's independent
upper bound gives equality. [Proof replay](../code/frame/check_q30_independent.py)

Weakley records that every half-size cover on $Q_6$ is monochromatic.
At order 30 the same frame proof also checks for both colours while allowing
attacking queens. The interpolation and span restrictions leave 366 of
2,070 canonical frames. For each, append two clauses, one requiring a queen
on each colour, and check the resulting refutation with DRAT-trim. All 366 are
unsatisfiable. At order 238 monochromaticity follows from Neuhaus as above.
This proves Weakley's Conjecture 4 throughout $n\equiv6\pmod8$.
[Weakley, §1](https://doi.org/10.37236/10617) · [Proof replay](../code/frame/check_q30_independent.py)

For even orders outside this progression the remaining question is whether
a board outside the nine listed in Theorem 1 can attain half-size with
queens on both colours. An asymptotic bound of Korsky would allow such
exceptions only at finitely many orders. It does not enumerate them.
[Korsky, Theorem 1.1](https://hexagonmath.org/pdf/2612.00069v1#page=1)

## Verification

The following checks run from the repository root with Python's standard
library and a C++20 compiler supporting 128-bit integers. The proof note
also gives a second argument after the spacing lemma.

```sh
python3 code/frame/check_q238_witness.py --neighbors
python3 code/frame/check_even_monochromatic_orders.py
python3 code/frame/check_neuhaus_mod6_gaps.py
python3 code/frame/check_compact_minority.py
c++ -std=c++20 -O3 code/frame/check_compact_even_frames.cpp -o /tmp/check_compact_even_frames
/tmp/check_compact_even_frames
```

The $Q_{30}$ replay uses the repository's PySAT environment and the pinned
CaDiCaL and DRAT-trim binaries from `scripts/get_tools.sh`. Run
`python code/frame/check_q30_independent.py` for independence and
`python code/frame/check_q30_independent.py --bichromatic` for the
two-colour case.

To construct fresh placements using the repository's PySAT environment, run
`python code/frame/construct_q238.py` and
`python code/frame/construct_q238.py --independent`. Either command prints
zero-based coordinates and checks the resulting placement.
