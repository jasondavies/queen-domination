# Checking the 17-element residue classes at order 130

**Theorem.** Every dominating set of 65 queens on the $130$-board is monochromatic.

Weakley's known construction attains this minimum. The [empty-axis reduction](q130-square-profile.md) and the [concentric-grid exclusion](q130-concentric.md) leave a single pair of diagonal residue counts for a bichromatic optimum. The argument below excludes it. Its 17 possible square widths each gave an unsatisfiable formula, and all 17 freshly generated proofs passed DRAT-trim. [Weakley, *Queen Domination of Even Square Boards*](https://doi.org/10.37236/10617)

Consider the remaining $(d_0,s_0)=(17,16)$ case of the [order-130 residue reduction](q130-square-profile.md). In the normalization used there both 17-element classes of empty coordinates have the same even residue modulo four, and all six other classes have size 16. The numbers of queen difference occurrences in the four residues are $(17,16,16,16)$ and the numbers of sum occurrences are $(16,16,17,16)$. The four coordinate parity classes contain $16,16,16,17$ queens in even/even, even/odd, odd/even and odd/odd order. Every occupied row and column contains exactly one queen.

## The square and its diagonal labels

Let $X,Y$ be the two 17-element classes. Their grid has 17 available difference occurrences and 16 sum occurrences. The two extreme lines of a longer axis would need 34 separate diagonals. Thus the grid bounds a square. Translate its centre to $(0,0)$ and write $w=2a$ for its half-span. Each extreme pair has the same residue modulo four, and both pairs have that same residue. Both translations are even, and are congruent modulo four. Difference and sum residues zero and two therefore keep their original meanings. We have $16\le a\le32$, with $X$ and $Y$ both in residue $w$ modulo four.

At each absolute radius $r<w$ the two sets $X,Y$ have the same number of coordinates. The central difference label zero occurs, and at least 32 distinct lines are required for the square's 64 boundary targets. These facts follow from the [boundary argument](bichromatic-odd-half-frames.md). All 17 differences are distinct. Otherwise at most 16 distinct differences and 16 distinct sums would remain, and every line would hit two boundary targets, each covered once. Corner tangents would then be impossible, so the central difference and sum lines would cover the four corners. Of the remaining differences, those entering the top side and those entering the bottom side would occur in equal numbers. Indeed the top and right open sides both have 15 targets, and a positive sum line hitting one necessarily hits the other. Subtracting these common lines equates the counts of positive and negative difference labels. Thus the total number of distinct differences in a lossless square is odd, contradicting 16. At least 15 distinct sums are needed alongside the 17 differences.

## The four 17-by-16 grids

Pair either 17-element axis with each odd residue of the other axis. Each of the resulting four grids uses 16 minority difference occurrences and 16 minority sum occurrences, whose two residues are determined by the target. Call the two extreme indices on the 17-element axis $-w,w$.

If the 16-element axis had span greater than $2w$, its two extreme lines would require 34 separate labels. If its span is equal to $2w$, only the two corner-to-corner lines can hit both of its extreme lines at target points. Every one of the 32 available labels must then hit at least one of the 34 extreme-line targets. If its span is smaller, the 32 targets on the two extreme lines of the 17-element axis need separate labels, so every label hits exactly one target on those lines, with every target covered once. Thus all minority occurrences give distinct labels within their families. In either span case, at least 30 distinct labels must hit the two extreme lines of the 17-element axis, since at most two of the labels can hit both. These conclusions apply separately to each of the four grids.

## Formula and replay

For a given $a$, every coordinate lies in $[-(129-w),129-w]$ since both axes contain $\pm w$. Select one board start on each axis. Simultaneous reflection in both axes allows a column start of at least $-64$, with the row start unrestricted. Place a variable at each possible queen position. Each board coordinate is either an empty line or contains exactly one queen, and outside-board coordinates hold neither. On all empty-column/empty-row intersections, the formula requires occupancy of the difference or sum diagonal. Diagonal flags are disjunctions of incident queen variables.

The formula enforces the stated counts of empty coordinates and queen occurrences. To count the latter, it uses one flag for a column and a residue of the row containing its queen. Such a flag counts precisely one queen because columns contain at most one. The square and mixed-grid requirements above further constrain the distinct labels. For a possible pair $v,v+2w$ of low-coordinate extremes in a 17-by-16 grid, a Boolean selector records that both are empty. When it holds, each occupied label for that grid must hit one of those two extremes at an empty high coordinate. At most two occupied labels of that grid can miss both high extremes, and each miss requires equality of spans. For strictly smaller span, an empty target on a high extreme cannot have both its labels occupied.

Each required condition holds for any hypothetical placement, so an unsatisfiable formula excludes its half-span. The [checker](../code/frame/check_q130_peak.py) builds each formula with PySAT, generates a fresh proof with CaDiCaL and replays it using DRAT-trim. The binaries are installed by `scripts/get_tools.sh`. For the two cyclic enumerations below, the checker also invokes a C++17 compiler as `c++`.

```sh
.venv/bin/python code/frame/check_q130_peak.py
```

## The cyclic calculation for $a=30,31$

When a mixed grid has strictly smaller low span, scale its 16 low coordinates in residue $r$ by $y\mapsto(y-r)/4$ and reduce modulo $a$. The resulting set $L\subset\mathbb Z/a\mathbb Z$ has size 16 because the span is less than $4a$. Define
$$
T(L)=\{k:L\subseteq (L+k)\cup(L-k)\}.
$$
For any high coordinate $x$, put $k=(x+w)/4\bmod a$. Each diagonal of the grid hits a target on one of the high extremes. If the target $(x,y)$ is covered by its difference line, that same line hits an extreme at a low coordinate congruent to $y-(x+w)$ modulo $4a$. For a sum line use $y+(x+w)$ instead. This proves $k\in T(L)$, with the same conclusion for the transposed grid. In the interval $[-w,w]$ only the two high extremes coincide under the displacement map, so there are 16 distinct displacements.

The two high axes have the same multiset of absolute coordinates. Consequently each displacement on either axis is a displacement of the other up to sign. The set $T(L)$ is symmetric, so it contains all displacements on both high axes. This holds for every strict mixed grid. If at least one such grid is strict we may choose its $T(L)$ as a common upper bound. Every other strict grid's shift set intersects that upper bound in at least 16 points.

Translation of $L$ preserves $T(L)$. The [cyclic census](../code/frame/q130_peak_cyclic.cpp) enumerates the 16-subsets containing zero, testing both cyclic shifts at each displacement. At $a=30$, 352 of the $\binom{29}{15}=77,558,760$ tested subsets admit at least 16 shifts, giving 16 distinct shift sets. At $a=31$, 240 of the $\binom{30}{15}=155,117,520$ subsets pass, giving 15 distinct shift sets. The formula allows all translates of every compatible subset. The four equal-span grids are allowed without imposing a shift set.

### Two possible omissions

Here is an additional exclusion for the case in which all four mixed grids have strict spans. Let
$$
H=\{\pm(w-4i):0\le i\le 8\}\setminus\{u\},\qquad
u\in\{32-w,w-32\}.
$$
We show that the two high classes of size 17 cannot both equal $H$. This handles two small cases where the cyclic restrictions alone give relatively weak SAT propagation.

For each odd residue, lift every compatible cyclic low set to coordinates in the possible board domain. Choose one representative per residue modulo $4a$ and check the strict span and board width. For each resulting 16-set, the 32 targets on the high extremes must have distinct labels, with exactly one chosen at each target. Introduce a bit per target, choosing its difference for one and its sum for zero. Every candidate difference and every candidate sum has a unique endpoint target. An interior cell with both labels available gives an implication from the bit indexing its sum to the bit indexing its difference. A cell with one possible label fixes that bit, and a cell with neither excludes the low set. The [finite checker](../code/frame/q130_peak_cyclic.py) closes the implications under composition and branches on undecided bits with exactly 16 ones. Each choice specifies the full sets of 16 differences and 16 sums for the grid.

For each omission and each odd residue the procedure gives 24 triples of low coordinates, differences and sums at $a=30$ and 16 at $a=31$. Pair four triples, one for each mixed grid. The left-right and bottom-top versions in the same low residue must have the same sum set, while the difference sets from opposite low residues must agree after negation upon transposition. Impose the board width on each axis. This leaves nine joint profiles per omission at $a=30$ and six at $a=31$.

The core diagonals covering $H\times H$ must form a vertex cover of the graph joining the difference and sum of each target. Branch on taking a difference or all its adjacent sums, allowing at most 17 differences and 16 sums. For either omission at either radius the three leaves already use all 17 differences and all 16 sums. They therefore give the full two residue-zero sets.

Given a joint profile and a core, keep all possible coordinates of the 16-element even class whose mixed targets are covered by the prescribed minority labels. Fewer than 16 choices on either axis excludes the profile. Each low-row/low-column intersection missing its residue-zero line forces a particular residue-two label, since its difference and sum have opposite even residues modulo four. Check their budgets. At every surviving choice, the 16-element even sets on both axes and all 16 residue-two differences are now forced. The mixed pairs of even residue classes force further residue-two sums whenever their difference is missing.

To finish, count the known labels in $[-32,32]$. All 65 difference occurrences are determined and distinct here. Each known distinct sum label in the interval uses a queen. Subtract from 65 the number of large differences and the maximum number of large sums to obtain a lower bound on the number of queens with both labels in the interval. Each such queen has row coordinate in the interval as the mean of its two labels, and these rows are distinct. At least 61 queens require such rows in every remaining case, but at most 56 rows are available at $a=30$ and at most 60 at $a=31$. Thus both omissions are excluded under the strict-span hypothesis.
