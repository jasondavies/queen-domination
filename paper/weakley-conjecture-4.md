# Weakley's monochromaticity conjecture for even boards

**Theorem (Weakley's Conjecture 4).** Let $n>4$ be even. Every set of $n/2$ queens dominating the $n\times n$ board occupies squares of a single colour. The queens may attack each other.

**Corollary.** Among all positive even orders, the ordinary queen domination number satisfies $\gamma(Q_n)=n/2$ exactly at

$$2,\quad4,\quad6,\quad10,\quad12,\quad18,\quad30,\quad130,\quad238.$$

At every other even order $\gamma(Q_n)\ge n/2+1$. This is sharp at every such order through 134. For every even $n\le120$ except $2,10$, the independent domination number is $n/2+1$. At $2,10$ it is $n/2$, and these are the only even orders at which independent half-size covers exist. [Monochromatic classification](queen-domination-half-bound.tex#L98) · [Weakley, Propositions 19 and 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf#page=12) · [Sequence consequences and constructions](#consequences-for-the-domination-sequence)

## Proof by board order

| Orders | Proof |
|---|---|
| $n\equiv4\pmod8$ | [Odd quarter and empty-line profiles](bichromatic-odd-quarter-frames.md) |
| $n\equiv6\pmod8$ | [Unrestricted half-size covers, Proposition 13](queen-domination-half-bound.tex#L756) |
| $n\equiv10\pmod{16}$ | [Grid means and parity](bichromatic-half-bound-mod16.md) |
| $n\equiv18\pmod{32}$ | [Odd-half frame and fifth moments](bichromatic-odd-half-frames.md) |
| $n\equiv2\pmod{32}$ | [Reflection and two square-sum bounds](bichromatic-remaining-odd-half.md) |
| $n\equiv8\pmod{16}$ | [Odd eighth, both span alternatives](bichromatic-odd-eighth-orders.md) |
| $16\mid n$ | The argument below |

The residue classes in the table partition the even integers. The proof for $16\mid n$ is included in detail here to specify exactly how the parity-mean alternatives fit together.

## Multiples of sixteen

Write $n=4m=8h$, with $h$ even. The order 16 has ordinary domination number 9 by [Weakley, Proposition 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf#page=17). Thus take $h\ge4$. Suppose $2m$ queens of both colours dominate. The [empty-line theorem](bichromatic-eight-unequal.md) gives $m$ empty lines of each parity on each axis, with single occupancy on every occupied row and column. The [balanced-colour reduction](bichromatic-balanced-colours.md) gives $m$ queens of each colour. Each colour covers two of the four $m\times m$ parity grids by diagonals.

Let $a,b$ be the differences of the two empty parity sums on columns and rows, respectively. If both vanish, the [equal-means reduction](bichromatic-even-square-variance.md#equal-parity-class-means-on-both-axes) leaves one colour sharing both empty means and the other differing on both axes. The [centred-square argument](bichromatic-centred-even-square.md#the-colour-sharing-both-coordinate-means) excludes this configuration by forcing a removable corner queen. If exactly one of $a,b$ vanishes, [one-axis reflection](bichromatic-eight-balanced.md#equal-parity-means-on-exactly-one-axis) would preserve a single coordinate parity about the board midpoint, an impossibility.

Assume $ab\ne0$. Centre each coordinate at its full empty-axis mean and apply the common scale $2/a$. The empty parity sums are now $1,-1$ and $t,-t$, $t=b/a\ne0$. With suitable parity names the two queen colours have column and row sums $(u,-tu)$ and $(v,tv)$. Call a colour *matched* when its parameter $u$ or $v$ equals $1$ or $-1$. This means that on the two grids served by that colour its queen-coordinate sum agrees with one of the empty-coordinate sums. The [first-moment identities](bichromatic-eight-means.md) give

$$ (t^2-1)(u-v)(u+v)=0. $$

The [even-square variance identity](bichromatic-even-square-variance.md) equates the two axis variances on both grids of any colour whose parameter has square different from one.

**Neither colour matched.** All four parity variances are equal. The [midpoint and reflection theorem](bichromatic-eight-means.md#equal-variances-and-the-board-midpoint) puts the mean of each colour and both full empty axes at the board midpoint. About that midpoint the two empty axes $X,Y$ and both full diagonal multisets are symmetric, and the two diagonal multisets coincide. Since $a,b$ are nonzero the individual parity means on both axes are nonzero. The [symmetric-rectangle theorem](bichromatic-eight-symmetric-rectangle.md) gives $X=Y$.

For clarity, in the identical-axis argument only the nonzero parity mean requires a check when applying it for even $h$. The symmetric full label multiset on this square has a double zero and every other label occurs once. Indeed if zero were absent, the $2m$ targets $(x,x)$ would require $2m$ sums of a single colour, which supplies at most $m$. Symmetry makes the zero multiplicity even, and the perimeter requires at least $4m-2$ distinct lines. On an empty parity set $T$ of size $m$, the square $T^2$ consequently has $m-1$ symmetric even differences and $m$ symmetric odd sums. Its mean is nonzero because $a\ne0$ and the full axis is centred. The [degree-six square lemma](bichromatic-even-square-one-repeat.md) and [reflection and progression argument](bichromatic-odd-eighth-orders.md#excluding-equal-spans) apply at every even $m\ge6$ with these hypotheses. They give too few occupied rows.

**Both colours matched.** Transposition interchanges $t$ with $1/t$ and changes the normalized pair $(u,v)$ to $(-u,v)$ (scale the new columns to sums $1,-1$). Hence we can arrange $v=-u=\pm1$. The first coordinates of the colours agree with the respective empty column parities, and both colours share the mean of the same empty row parity. Their mean column centres average to the board midpoint because the occupied and empty columns have the same overall mean and partition the board axis. The other empty row parity has a different mean since $b\ne0$. The [complementary matched-axis theorem](bichromatic-centred-even-square.md#complementary-matched-axes) excludes both the row-reflection and the column-reflection alternatives.

**Exactly one colour matched.** Then $u^2\ne v^2$, so the first-moment identity forces $t=\pm1$. Reflecting the ordinate if necessary gives $t=1$ while keeping track of the original parity names. Interchanging the row parity names interchanges the two colours and changes the sign of $t$; another ordinate reflection restores $t=1$. Interchanging *both* sets of parity names and renormalizing the sign of the common scale changes the signs of $u,v$. These choices put the sole matched colour at $u=1$. The [aligned reflection](bichromatic-aligned-anti-reflection.md) and the [two symmetric-hull exclusions](bichromatic-aligned-frame.md) now give a contradiction. For the larger hull, the cubic identity forces the omitted interior coordinate to be the last one in the progression. Its column span and the integer physical centres cannot then satisfy the board sum identity.

These three alternatives exhaust $ab\ne0$ and finish the proof.

## Verification

Each symbolic reduction links its exact checker. The scripts use SymPy over rational function fields, or integer coefficient identities, to verify the displayed eliminations. For the sixth-degree square identity, the aligned reflection, and the last cubic factorization, the commands are

~~~sh
python3 code/frame/check_even_square_one_repeat.py
python3 code/frame/check_aligned_anti_reflection.py
python3 code/frame/check_aligned_frame_hole.py
~~~

The separate [finite radius verifier](../code/frame/check_odd_eighth_frames.py) also gives 1,150 DRAT-verified exclusions at $88,104,120$. These checks use the radius representation and board square sum directly. They provide a finite cross-check of the geometric proof at those orders. The [proof for $n\equiv2\pmod{32}$](bichromatic-remaining-odd-half.md) contains a further replay for the reflected-axis case at 98.

## Consequences for the domination sequence

Let $a(n)=\gamma(Q_n)$. Adding a boundary row and column and placing a queen at their common corner gives $a(m+1)\le a(m)+1$. Thus whenever $m$ is odd, $a(m)=(m+1)/2$ and $m+1$ is outside the nine equality orders, we have $a(m+1)=(m+1)/2+1$. Two corner extensions of the 119-queen cover of $Q_{238}$ also give $a(240)=121$. [A075458](https://oeis.org/A075458) · [The nine equality orders](queen-domination-half-bound.tex#L57)

**Even orders through 134.** Weakley's Proposition 21 supplies the ordinary upper bounds at every even order through 122, and at 126 and 132. The following placements fill 124 and 128. The half-size cover at 130 and Neuhaus's value at 134 complete this range. [Weakley, Proposition 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf#page=17) · [Neuhaus, Appendix C](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=135)

- $a(124)=63$. Embed Neuhaus's 61-queen placement on $Q_{121}$ in $[-60,63]^2$, keeping the thesis's centred $(\text{column},\text{row})$ coordinates. The 132 uncovered squares split into two sets of 66, covered by $(62,-38)$ and $(32,62)$ respectively. [Neuhaus, Appendix B, placement 8](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=128) · [Full placement](../data/frame/q124_63.json)
- $a(128)=65$. In Östergård and Weakley's $Q_{129}$ placement, delete the row and column with index 64, losing $(62,64)$ and $(64,-36)$. Add $(62,-36)$. Of the 49 remaining holes, 14 lie on $y-x=2$ and 36 lie on $x+y=28$, with $(13,15)$ counted twice. A queen there completes the cover. [Östergård and Weakley, p. 17](https://www2.math.ethz.ch/EMIS/journals/EJC/Volume_8/PDF/v8i1r29.pdf#page=17) · [Full placement](../data/frame/q128_65.json)

**Beyond 134.** Neuhaus gives $a(4k+1)=2k+1$ for $33\le k\le49$ and for $k=53,55$. His optimal odd covers at 143, 163 and 183 yield three further successors. Hence $a(n)=n/2+1$ for $n=134,138,\ldots,198$ in steps of four, and for $n=144,164,184,214,222$. Neuhaus had already obtained $134,142,\ldots,198$ in steps of eight, as well as 214 and 222. For every multiple of four from 136 through 200, two further corner extensions starting from the even board of order $n-2$ give $a(n)\le n/2+2$. The classification gives $a(n)\ge n/2+1$ throughout that range. [Neuhaus, §3.6](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=69) · [Neuhaus's list of exact values](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=135)

**Independent covers.** The following changes to Neuhaus's independent placements give $i(Q_n)=a(n)=n/2+1$ at the indicated orders. Use the zero-based ordered pairs as written in his coordinate files. The retained interval applies to both axes. A direct square-by-square check gives domination in each row of the table, and the lists of column, row, difference and sum labels each have $n/2+1$ distinct entries. [Neuhaus's coordinate files, Appendix B](https://github.com/stefanneuhaus/queens-domination-solutions/tree/d0773ff20979af17d78cc2180bf219f96196f278/phd_thesis_appendix)

| $n$ | Original board (placement number) | New board interval | Remove | Add |
|---:|---|---|---|---|
| 140 | 141 (12) | $[1,140]$ | $(0,0)$ | $(1,1)$ |
| 144 | 145 (14) | $[1,144]$ | — | — |
| 146 | 145 (14) | $[0,145]$ | $(74,74)$ | $(145,145),(4,144)$ |
| 160 | 161 (18) | $[1,160]$ | — | — |
| 162 | 161 (18) | $[0,161]$ | $(94,94)$ | $(161,161),(28,160)$ |
| 176 | 177 (23) | $[1,176]$ | — | — |
| 178 | 177 (23) | $[0,177]$ | $(94,94)$ | $(177,177),(12,176)$ |

Kong's independent 111-queen placement on $Q_{221}$ avoids the boundary. Retaining $[-109,110]^2$ gives $i(Q_{220})=a(220)=111$. On $[-110,111]^2$, replace $(4,4)$ by $(92,-84)$ and add $(111,111)$. The resulting 112 queens cover every square and have distinct labels in all four families, so $i(Q_{222})=a(222)=112$. [Kong, Proposition 10.1 and Appendix B](https://arxiv.org/html/2609.01513v2#S10.SS1)

**Both parities.** Finozhenok and Weakley proved that an odd board has $a(n)=(n-1)/2$ exactly at 3 and 11. Together with the even classification this gives $a(n)=\lfloor n/2\rfloor$ exactly at $2,3,4,6,10,11,12,18,30,130,238$. Thus 238 is the largest board of either parity that can be dominated with at most half its order in queens. Korsky's asymptotic lower bound $(1/2+c)n$ for some $c>0$ also implies that each fixed value of the excess $a(2k)-k$ occurs only finitely often. [Finozhenok and Weakley](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p295.pdf) · [Korsky, Theorem 1.1](https://hexagonmath.org/pdf/2612.00069v1#page=1)
