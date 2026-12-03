# Weakley's monochromaticity conjecture for even boards

**Theorem (Weakley's Conjecture 4).** Let $n>4$ be even. Every set of $n/2$ queens dominating the $n\times n$ board occupies squares of a single colour. The queens may attack each other.

**Corollary.** Among all positive even orders, the ordinary queen domination number satisfies $\gamma(Q_n)=n/2$ exactly at

$$2,\quad4,\quad6,\quad10,\quad12,\quad18,\quad30,\quad130,\quad238.$$

At every other even order $\gamma(Q_n)\ge n/2+1$. [Hexagon v1](https://hexagonmath.org/2612.00256v1) gives equality at every such order through 134. The [post-submission placements](#post-submission-placements) extend the consecutive range through 240. The [independent placements below](#independent-domination-through-240) likewise give $i(Q_n)=n/2+1$ at every even order through 240 except $2,10$. At $2,10$ it is $n/2$, and these are the only even orders at which independent half-size covers exist. [Monochromatic classification](queen-domination-half-bound.tex#L98) · [Weakley, Propositions 19 and 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf#page=12) · [Sequence consequences and constructions](#consequences-for-the-domination-sequence)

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

### Post-submission placements

[Hexagon v1](https://hexagonmath.org/2612.00256v1) leaves ten even orders between 134 and 198 with two possible values. The placements below give $n/2+1$ queens at each. The classification rules out $n/2$ at all ten, so $a(n)=n/2+1$ for every even $134\le n\le198$.

| $n$ | Queens (coordinates) | $t$ | First missing difference magnitudes (even, odd) | First missing sum magnitudes (even, odd) |
|---:|---:|---:|---:|---:|
| 136 | [69](../data/frame/q136_69.json) | 3 | 16, 55 | 14, 53 |
| 148 | [75](../data/frame/q148_75.json) | −12 | 18, 59 | 16, 57 |
| 152 | [77](../data/frame/q152_77.json) | −34 | 18, 61 | 16, 59 |
| 156 | [79](../data/frame/q156_79.json) | −33 | 18, 61 | 18, 61 |
| 168 | [85](../data/frame/q168_85.json) | −11 | 20, 67 | 18, 65 |
| 172 | [87](../data/frame/q172_87.json) | −37 | 20, 69 | 18, 67 |
| 180 | [91](../data/frame/q180_91.json) | −30 | 22, 71 | 20, 69 |
| 188 | [95](../data/frame/q188_95.json) | −36 | 22, 75 | 20, 73 |
| 192 | [97](../data/frame/q192_97.json) | — | 20, 75 | 76, 21 |
| 196 | [99](../data/frame/q196_99.json) | 14 | 22, 79 | 20, 77 |

**Construction.** Use zero-based column and row coordinates. Except at 192, set $h=n/2$. The placement consists of $n/4-1$ pairs reflected through $(h,h)$ and three queens at $(0,h+2t)$, $(h,h)$ and $(h+2t,0)$. At 192 set $h=95$. There are 48 pairs reflected through $(95,95)$ and one queen at $(191,191)$.

The search matched absolute diagonal labels. Write $d=(y-x)/2$ and $s=(x+y-2h)/2$. A reflected pair with $|d|=u$ and $|s|=v$ uses coordinate magnitudes $u+v$ and $|u-v|$ about $h$. The required magnitudes for the pairs are $2,4,\ldots,h-2$ in the three-queen construction and $1,3,\ldots,95$ at order 192. Choose a matching of the difference and sum labels in which each required coordinate magnitude occurs twice across the matched pairs. Represent each pair by an edge between its two magnitudes. Every vertex then has degree two. Orient each cycle so that each magnitude serves once as a column magnitude and once as a row magnitude. Choosing the coordinate signs to realize $u,v$ gives the two reflected queen positions for each edge.

**Coverage.** The coordinates occupy every even column and every even row. It suffices to check odd-column, odd-row squares. The table gives, for each parity, the least nonnegative magnitude for which at least one sign is absent from the queen labels. For a square missed by both diagonal families, $|d|$ and $|s|$ must each be at least the corresponding entry. At the same time,
$$
 |d|+|s|=\max(|x-h|,|y-h|).
$$

When $h=n/2$, an odd-column, odd-row square has $d+s=y-h$ odd. Either way of choosing opposite parities in its table row gives a lower bound of $h+1$ for $|d|+|s|$, while the right-hand side is at most $h-1$. At 192 the corner queen covers the last row and column. The remaining odd coordinates range from 1 to 189, so the right-hand side is at most 94. Here $d+s$ is even, and the two same-parity bounds are $20+76=96$ and $75+21=96$. This proves domination in every row of the table. A separate direct verifier checks every square against the saved queens. [Coordinate verifier](../code/frame/check_even_sequence_witnesses.py)

### Even orders from 200 through 240

The sixteen placements below attain the lower bound $a(n)\ge n/2+1$ supplied by the classification at these orders. Together with the values at 214, 220, 222, 238 and 240, they complete the consecutive run of exact values. Thus, for even $n\le240$, the nine equality orders have $a(n)=n/2$ and every other order has $a(n)=n/2+1$.

| $n$ | Queens (coordinates) | Centre $(h,h)$, value of $h$ | Reflected pairs | First missing difference magnitudes (even, odd) | First missing sum magnitudes (even, odd) |
|---:|---:|---:|---:|---:|---:|
| 200 | [101](../data/frame/q200_101.json) | 99 | 50 | 20, 79 | 80, 21 |
| 202 | [102](../data/frame/q202_102.json) | 100 | 50 | 20, 79 | 22, 81 |
| 204 | [103](../data/frame/q204_103.json) | 101 | 51 | 22, 79 | 80, 23 |
| 206 | [104](../data/frame/q206_104.json) | 102 | 50 | 20, 81 | 22, 83 |
| 208 | [105](../data/frame/q208_105.json) | 104 | 51 | 24, 83 | 22, 81 |
| 210 | [106](../data/frame/q210_106.json) | 104 | 49 | 22, 83 | 22, 83 |
| 212 | [107](../data/frame/q212_107.json) | 105 | 53 | 22, 83 | 84, 23 |
| 216 | [109](../data/frame/q216_109.json) | 108 | 53 | 24, 87 | 22, 85 |
| 218 | [110](../data/frame/q218_110.json) | 108 | 51 | 86, 23 | 86, 23 |
| 224 | [113](../data/frame/q224_113.json) | 112 | 55 | 88, 25 | 88, 25 |
| 226 | [114](../data/frame/q226_114.json) | 112 | 53 | 90, 25 | 88, 23 |
| 228 | [115](../data/frame/q228_115.json) | 114 | 56 | 26, 91 | 24, 89 |
| 230 | [116](../data/frame/q230_116.json) | 114 | 57 | 90, 23 | 92, 25 |
| 232 | [117](../data/frame/q232_117.json) | 115 | 58 | 24, 91 | 92, 25 |
| 234 | [118](../data/frame/q234_118.json) | 116 | 58 | 24, 91 | 26, 93 |
| 236 | [119](../data/frame/q236_119.json) | 117 | 59 | 26, 93 | 92, 25 |

Each coordinate file specifies the queens outside the reflected pairs. The construction again matches absolute difference and sum labels. At 210, 218 and 226, seven queens inside the first $n-1$ rows and columns supply the labels left over from pairing, and a queen at $(n-1,n-1)$ covers the last row and column.

For a direct proof of coverage, the coordinates in each linked file occupy every even row and column. If $h=n/2-1$, they also include $(n-1,n-1)$. Thus each remaining target $(x,y)$ has both coordinates odd and satisfies $\max(|x-h|,|y-h|)\le h-1$. Compute the occupied diagonal labels $d=(y-x)/2$ and $s=(x+y-2h)/2$ from the queens. As in the preceding table, the entries are the first magnitudes of each parity missing at least one sign. At a target, $d+s=y-h$, so the two labels have opposite parity for even $h$ and the same parity for odd $h$. In each row of the table both allowed sums of missing magnitudes are at least $h+1$. A missed target would therefore have $|d|+|s|\ge h+1$, contradicting the coordinate bound and the identity $|d|+|s|=\max(|x-h|,|y-h|)$. The coordinate verifier also tests ordinary queen attacks on every square. [Direct verifier](../code/frame/check_even_sequence_witnesses.py)

Four of these certificates also give exact odd-order values. At 202, 226, 230 and 234, removing the corner queen and its row and column leaves a cover, as verified directly. The odd-board lower bound then gives $a(201)=101$, $a(225)=113$, $a(229)=115$ and $a(233)=117$. [Finozhenok and Weakley](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p295.pdf)

### Independent domination through 240

For even $n\le240$, the independent domination number is $n/2$ at $2$ and $10$ and $n/2+1$ everywhere else. In particular, $\gamma(Q_{130})=65$ and $i(Q_{130})=66$.

**Lower bound.** Every independent cover is a cover, so the classical half-board lower bound applies. For $n>4$, the paper proves that every half-size cover is monochromatic. Weakley's Proposition 19 restricts independent monochromatic half-size covers to $2$ and $10$. With $i(Q_4)=3$, this gives $i(Q_n)\ge n/2+1$ at every other even order. [Updated repository manuscript, introduction and Corollary 4](queen-domination-half-bound.pdf#page=2)

**Upper bound.** [Hexagon v1](https://hexagonmath.org/2612.00256v1) determines the independent values through 120 and supplies ten more upper bounds at $140,144,146,160,162,176,178,220,222,238$. The fifty post-submission placements below cover every remaining even order through 240 with $n/2+1$ independent queens. Each link gives zero-based column and row coordinates.

| Even orders | Independent placements by board order |
|---|---|
| 122–140 | [122](../data/frame/q122_independent_62.json), [124](../data/frame/q124_independent_63.json), [126](../data/frame/q126_independent_64.json), [128](../data/frame/q128_independent_65.json), [130](../data/frame/q130_independent_66.json), [132](../data/frame/q132_independent_67.json), [134](../data/frame/q134_independent_68.json), [136](../data/frame/q136_independent_69.json), [138](../data/frame/q138_independent_70.json) |
| 142–160 | [142](../data/frame/q142_independent_72.json), [148](../data/frame/q148_independent_75.json), [150](../data/frame/q150_independent_76.json), [152](../data/frame/q152_independent_77.json), [154](../data/frame/q154_independent_78.json), [156](../data/frame/q156_independent_79.json), [158](../data/frame/q158_independent_80.json) |
| 162–180 | [164](../data/frame/q164_independent_83.json), [166](../data/frame/q166_independent_84.json), [168](../data/frame/q168_independent_85.json), [170](../data/frame/q170_independent_86.json), [172](../data/frame/q172_independent_87.json), [174](../data/frame/q174_independent_88.json), [180](../data/frame/q180_independent_91.json) |
| 182–200 | [182](../data/frame/q182_independent_92.json), [184](../data/frame/q184_independent_93.json), [186](../data/frame/q186_independent_94.json), [188](../data/frame/q188_independent_95.json), [190](../data/frame/q190_independent_96.json), [192](../data/frame/q192_independent_97.json), [194](../data/frame/q194_independent_98.json), [196](../data/frame/q196_independent_99.json), [198](../data/frame/q198_independent_100.json), [200](../data/frame/q200_independent_101.json) |
| 202–220 | [202](../data/frame/q202_independent_102.json), [204](../data/frame/q204_independent_103.json), [206](../data/frame/q206_independent_104.json), [208](../data/frame/q208_independent_105.json), [210](../data/frame/q210_independent_106.json), [212](../data/frame/q212_independent_107.json), [214](../data/frame/q214_independent_108.json), [216](../data/frame/q216_independent_109.json), [218](../data/frame/q218_independent_110.json) |
| 222–240 | [224](../data/frame/q224_independent_113.json), [226](../data/frame/q226_independent_114.json), [228](../data/frame/q228_independent_115.json), [230](../data/frame/q230_independent_116.json), [232](../data/frame/q232_independent_117.json), [234](../data/frame/q234_independent_118.json), [236](../data/frame/q236_independent_119.json), [240](../data/frame/q240_independent_121.json) |

Every placement occupies all even columns and all even rows, with one additional queen on an odd column and an odd row. For example, on $Q_{194}$ the additional queen is at $(93,101)$. Of the 97 queens on even coordinates, 88 form 44 pairs related by a half-turn about $(97,97)$. To verify a placement, the replay tests ordinary queen attacks on every board square, then counts the distinct values of $x$, $y$, $y-x$ and $y+x$. Each of these four counts equals the number of queens, which proves independence. Run `python3 code/frame/check_even_sequence_witnesses.py` from the repository root to check all fifty placements. [Direct verifier](../code/frame/check_even_sequence_witnesses.py)
