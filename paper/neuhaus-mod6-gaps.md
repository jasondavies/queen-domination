# Half-size covers at orders 78, 86 and 94

For $n=78,86,94$, every dominating set has at least $n/2+1$ queens.
The independent upper bounds of Östergård and Weakley then give
$$\gamma(Q_{78})=i(Q_{78})=40,\qquad
\gamma(Q_{86})=i(Q_{86})=44,\qquad
\gamma(Q_{94})=i(Q_{94})=48.$$
[Weakley, Proposition 21](https://doi.org/10.37236/10617)

Neuhaus's Theorem 4.25 excludes nonorthodox half-size covers for $n\equiv6\pmod8$
and $n\ge96$. We extend his argument to the three indicated orders. The finite
calculation replaces the last inequality of Lemma 4.18 for the specific
loss-free square supplied by Proposition 4.19. A second finite calculation
then excludes all possible frames. We also audit the numerical assumptions
in Neuhaus’s subsequent argument. All page numbers refer to
the printed pages. [Neuhaus, chapter 4](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=98)

## The four residue grids

Suppose a nonorthodox half-size cover exists. Put $m=(n-2)/4$ and $z=m+1$,
so the board carries $m+z$ queens. In Neuhaus's coordinates centred on the
square from Proposition 4.19, the minority has $m$ queens, the majority $z$.
There are exactly $c_p=r_q=z$ empty columns and rows of the distinguished
parities. The numbers of empty columns and rows of the complementary parities
are each at least $m$, because at most $m+z$ lines of either kind are occupied.
[Neuhaus, pp. 88–89](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=100)

Lemmas 4.15 and 4.17 apply for $n\ge74$. If the desired spacing
$a=2,\ \alpha=c_p/2$ fails, the minority occupies at least $m-2$ different
diagonals in residue class zero modulo six in **each** diagonal family.
At least $m-4$ minority queens consequently have both coordinates divisible
by three. In these exceptional configurations the $z$ distinguished empty
columns avoid residue zero modulo three and split equally between the two
remaining residues of their parity, as do the distinguished empty rows.
These are the configurations and residue counts used on pp. 85–87.
[Neuhaus, proof of Lemma 4.18](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=98)

Every column divisible by three must be occupied. Otherwise it has the
complementary parity, and the minority must attack its targets on at least
$m$ empty rows of the complementary parity. The zero-mod-six diagonals
can reach only one row class modulo six in this column. Its capacity is
$\lceil n/6\rceil$. The other minority diagonals can reach at most four
more targets. For our three boards $m-\lceil n/6\rceil$ is $6,6,7$,
respectively. This is impossible. Transposition proves the row assertion.

Write $D_i,S_i$ for the numbers of occupied majority difference and sum
diagonals in residue $i\in\{1,3,5\}$ modulo six. A queen contributes at
most once to $D_3+S_3$ unless both its coordinates are divisible by three.
At most $\lceil n/3\rceil+2$ queens in total can occupy columns divisible
by three, since column deficit is at most two by Proposition 4.1. At least
$m-4$ of these are minority queens. Thus
$$D_3+S_3\le z+\lceil n/3\rceil+2-(m-4)=\lceil n/3\rceil+7.$$

Translate both coordinate systems by three if needed, preserving both diagonal
residues and making the distinguished empty columns even. Their residues 2
and 4 each have $c=z/2$ columns. Let $r_1,r_5$ be the numbers of odd empty rows
in residues 1 and 5. We have $r_1+r_5\ge m$ and $r_j\le\lceil n/6\rceil$.
Each of the following grids requires majority diagonal coverage.

| Columns mod 6 | Rows mod 6 | Column count | Row count | Difference count | Sum count |
| --- | --- | ---: | ---: | ---: | ---: |
| 2 | 1 | $c$ | $r_1$ | $D_5$ | $S_3$ |
| 2 | 5 | $c$ | $r_5$ | $D_3$ | $S_1$ |
| 4 | 1 | $c$ | $r_1$ | $D_3$ | $S_5$ |
| 4 | 5 | $c$ | $r_5$ | $D_1$ | $S_3$ |

For $c,r\ge2$, coverage of a grid by $d$ difference and $s$ sum diagonals
requires $d+s\ge c+r-2$, by counting the $2c+2r-4$ perimeter targets.
At equality the vanishing polynomial of the diagonals and bivariate Lagrange
interpolation require
$$[u^{c-1}](1-u)^d(1+u)^s=0.$$
Indeed, this is the coefficient of $x^{c-1}y^{r-1}$ in its top homogeneous
part. Both sizes exceed four on these grids. [Interpolation proof](even-frame-interpolation.md)

We may pad each diagonal family to $z$ distinct labels by adding arbitrary
unused labels in residue 1 or 5, since this preserves coverage and $D_3+S_3$.
The [integer checker](../code/frame/check_neuhaus_mod6_gaps.py) minimizes
$D_3+S_3$ among nonnegative triples summing to $z$ subject to all four grid
tests and the indicated bounds on $r_1,r_5$. It computes the following
incompatible bounds.

| $n$ | Required minimum | Available maximum |
| ---: | ---: | ---: |
| 78 | 34 | 33 |
| 86 | 38 | 36 |
| 94 | 42 | 39 |

Consequently $a=2,\ \alpha=c_p/2$ at these orders.

## Finite elimination after the spacing lemma

In coordinates centred on the distinguished square, its empty column and row
sets coincide by Neuhaus's Lemma 4.13. The finite exclusion above leaves
the reflected spacing-two runs, so both sets have the form
$$H_a=\{\pm a,\pm(a+2),\ldots,\pm(a+z-2)\}.$$
Indeed the square has two reflected runs of $z/2$ lines of spacing two on
each axis, as in (4.13). The runs are disjoint since their union has $z$
elements. Thus $a\ge1$ and $2h\le n-1$ for $h=a+z-2$.
[Neuhaus, p. 93](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=105)

For any grid of empty targets, make a bipartite graph with one edge
$(y-x,y+x)$ per target. Its occupied difference and sum labels must form a
vertex cover. To enumerate necessary labels, choose a difference label $t$
on an uncovered edge. Either include $t$ or include every neighboring sum
label. Stop when all edges are covered. Discard a branch if either family
exceeds the available queen count. Every placement extends at least one
terminal pair of label sets in this search, including placements that use
additional labels or repeat a required label.

On $H_a\times H_a$ there are $z-1$ minority queens. The enumeration returns
48, 53 and 58 terminal pairs over all possible $a$ on the respective boards.
Each terminal pair consists of the same negation-invariant set $L$ of $z-1$
labels in each family, so every minority diagonal occurs once. Let $C',R'$
denote the complementary-parity empty columns and rows. Each has at least
$z-1$ members and therefore at least $z/2$ distinct absolute values.
Since $\pm h$ lie on both board axes, each absolute value is at most $n-1-h$.
A pair of radii $u,v$ can meet at a covered target only if
$|u-v|\in L$ or $u+v\in L$. The checker selects $z/2$ possible column radii
and intersects their sets of permissible row radii, stopping whenever fewer
than $z/2$ remain.

For each order this leaves only $L=\{2-z,4-z,\ldots,z-2\}$ and one case
at $a=1$ with every label divisible by four. In the latter case every
minority queen has even coordinates. Each majority queen has one even
coordinate, giving $2(z-1)+z$ even coordinate occurrences. On each axis
the $z$ distinguished odd empty lines and the $|C'|$ complementary even
empty lines leave $z-1$ occupied odd lines. These require at least $z-1$
of the $2z-1$ queen coordinates, leaving at most $z$ even occurrences on
that axis. The two axes together allow only $2z$. This excludes the
step-four case. [Minority-profile checker](../code/frame/check_compact_minority.py)

For the remaining $L$, every $x\in C'$ and $y\in R'$ satisfies
$\big||x|-|y|\big|\le z-2$. On each axis the complementary radii have
a common parity opposite to $a$ and span at least $z-2$, since there are
at least $z/2$ of them. The largest column radius is at most $z-2$ above
the smallest row radius, and conversely. Adding these two inequalities
shows that both spans equal $z-2$, with identical endpoints on the two axes.
Consequently $C'$ and $R'$ each occupy all but at most one position of a
common signed band $H_b$, with $b\ge0$ of the complementary parity.
If $b=0$, the band has $z-1$ positions and every position is required.
Otherwise its span on each axis even after one omission is at least
$2(b+z-2)-2$, which must fit within $n-1$.

The second checker enumerates those bands and the possible omissions on
each axis, using transposition to order the two omissions. For each such
frame it runs the vertex-cover recursion on the mixed targets
$(H_a\times R')\cup(C'\times H_a)$ with a budget of $z$ majority queens.
At each leaf it enumerates every board translation independently on each axis
that contains all its empty lines. Every other line is occupied. There are
either $n/2$ occupied lines, each used once, or $n/2-1$, in which case every
possible repeated line is tried. This gives the complete lists of possible
first and second coordinate moments.

Write $X_1,X_2,Y_1,Y_2$ for the resulting sums and sums of squares. Counting
diagonal occurrences with multiplicity over all queens gives
$$
\sum t=Y_1-X_1,\qquad
\sum s=Y_1+X_1,\qquad
\sum t^2+\sum s^2=2(X_2+Y_2).
$$
Subtract the known minority occurrences and one occurrence per required
majority label. The remaining majority labels must be odd integers of
absolute value at most $2(n-1-h)$. The checker allows arbitrary repeats
and tests every completion of these residual moments. For two labels in one
family, their sum and squared difference determine the pair up to exchange.

| Order | Frames up to transposition | Terminal majority label pairs (counted per branch) | Moment-compatible |
| ---: | ---: | ---: | ---: |
| 78 | 48,520 | 19,892 | 0 |
| 86 | 69,839 | 25,974 | 0 |
| 94 | 97,512 | 33,184 | 0 |

This excludes the nonorthodox case at all three orders using the spacing
conclusion above. Both finite checks can be reproduced from the repository
root. [Majority-profile checker](../code/frame/check_compact_even_frames.cpp)

```sh
python3 code/frame/check_compact_minority.py
c++ -std=c++20 -O3 code/frame/check_compact_even_frames.cpp -o /tmp/check_compact_even_frames
/tmp/check_compact_even_frames
```

## Independent audit of the numerical hypotheses after Lemma 4.18

We use Neuhaus's remaining structural deductions under this conclusion with
$c_p=z\in\{20,22,24\}$. Here $w$ denotes his even span of the distinguished
square, $x''$ its common displacement from Lemma 4.20, and $x'_2$ the
displacement on the opposite horizontal side.

* **Lemma 4.20, pp. 90–92.** The lower order bound enters through Lemma 4.18.
  Once the selected spacing is known, (4.7)–(4.12) and the four conclusions
  follow, including $w\ge3n/4-3/2=3z-3$ and $|x'_2-x''|\le2$.
* **Lemma 4.21, pp. 93–94.** In the positive-displacement case the intersection
  column $w/2-2z+10$ is strictly between $\pm(w/2-z+2)$ because
  $z>8$ and $w>3z-12$. In the negative-displacement case put $M=w/2-z+2$.
  The four columns $-(w/2-2i)$, $1\le i\le4$, belong to $C^p$ since $z\ge10$.
  The lower intersections $M-2i$ lie in $(-M,M)$ since $2M>8$.
  The upper intersections are $-M-(x'_2+x'')-2i$. These exceed $-M$
  since $x'_2+x''\le-10$. Their upper bound follows from
  $w+x'_2+x''\ge2(r_{\bar q}-1)\ge2z-4$, the span of the
  distinct empty rows at spacing at least two. Thus $-(x'_2+x'')\le2M$,
  and all four upper intersections are strictly below $M$. This supplies
  both uses of $c_p>24$ in the original argument and gives $-3\le x''\le1$.
* **Lemma 4.22 and Proposition 4.23, pp. 95–97.** The bounds on unproductive
  diagonals use (4.13), (4.16) and the displacement bounds. Their symmetry
  argument applies at these three orders.
* **Lemma 4.24, pp. 97–99.** The bounds needed for the six test squares and
  their diagonals are $n\ge54$ and $n>50$ once $|x''|\le3$.
* **Theorem 4.25, pp. 99–105.** After $|x''|\le1$ has been established,
  the numerical comparison on p. 100 is $w/2+3<w-z+x''$.
  Since $w$ is even and $w\ge3z-3$, the three lower bounds on $w/2-z$
  are $9,10,11$. Each exceeds four. The same bound gives $z-2<w/2$.
  The remaining endpoint and waste counts apply for these values of $w,z$.

Hence the proof of Theorem 4.25 excludes a nonorthodox half-size cover on
each of the three boards. An orthodox half-size cover on an even board
is monochromatic, by counting the occupied rows and columns of the specified
parities. Weakley excludes monochromatic half-size covers at all three orders
and gives the independent upper bounds. [Neuhaus, §4.4](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=101) · [Weakley](https://doi.org/10.37236/10617)
