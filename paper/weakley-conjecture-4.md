# Weakley's monochromaticity conjecture for even boards

**Theorem (Weakley's Conjecture 4).** Let $n>4$ be even. Every set of $n/2$ queens dominating the $n\times n$ board occupies squares of a single colour. The queens may attack each other.

**Corollary.** Among all positive even orders, the ordinary queen domination number satisfies $\gamma(Q_n)=n/2$ exactly at

$$2,\quad4,\quad6,\quad10,\quad12,\quad18,\quad30,\quad130,\quad238.$$

At every other even order $\gamma(Q_n)\ge n/2+1$. Through order 120 this inequality is an equality outside the displayed list. The same upper-bound source also gives $\gamma(Q_{122})=62$, $\gamma(Q_{126})=64$, and $\gamma(Q_{132})=67$. Also, for every even $n\le120$ except $2,10$, the independent domination number is $n/2+1$; at $2,10$ it is $n/2$. These conclusions follow by combining the theorem with the [monochromatic classification](queen-domination-half-bound.tex#L98), Weakley’s classification of independent monochromatic half-size sets in [Proposition 19](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf#page=12), and the small orders and upper bounds in [Proposition 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf#page=17).

## Proof by board order

| Orders | Proof |
|---|---|
| $n\equiv4\pmod8$ | [Odd quarter and empty-line profiles](bichromatic-odd-quarter-frames.md) |
| $n\equiv6\pmod8$ | [Unrestricted half-size covers, Proposition 8](queen-domination-half-bound.tex#L410) |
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
