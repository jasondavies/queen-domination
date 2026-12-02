# Weakley’s conjecture for boards of order 10 modulo 16

**Theorem.** If a board of order $8h+2$, with $h\ge1$, has a dominating set of $4h+1$ queens using both square colours, then $h$ is even. In particular, every half-size cover at an order $n\equiv10\pmod{16}$ is monochromatic.

The proof uses the empty rows and columns of each parity. A sharp bound for diagonal coverage forces an equality of coordinate means. Its integrality and parity give the obstruction. The same bound shows that on boards of order divisible by four, a bichromatic half-size cover with unequal colour counts requires $n\equiv4\pmod{16}$.

## Scope of the current results

Weakley’s Conjecture 4 asks whether every $n/2$-queen dominating set at even $n>4$ is monochromatic. The [complete proof](weakley-conjecture-4.md) assembles the cases in this table. The exact orders in its second column use the [monochromatic classification](queen-domination-half-bound.tex#L98).

| Board orders $n>4$ | Orders attaining the half-board bound | Proof |
|---|---|---|
| $n\equiv4\pmod8$ | $12$ | [All odd values of $n/4$](bichromatic-odd-quarter-frames.md) |
| $n\equiv6\pmod8$ | $6,30,238$ | [Unrestricted half-size covers, Proposition 13](queen-domination-half-bound.tex#L756) |
| $n\equiv10\pmod{16}$ | $10$ | Grid means and parity, below |
| $n\equiv18\pmod{32}$ | $18$ | [Fifth-moment exclusion](bichromatic-odd-half-frames.md) |
| $n\equiv2\pmod{32}$ | $130$ | [Low-axis reflection and nested square sums](bichromatic-remaining-odd-half.md) |
| $n\equiv8\pmod{16}$ | None | [Both span alternatives for odd eighths](bichromatic-odd-eighth-orders.md) |
| $16\mid n$ | None | [Parity means, reflection and the last aligned frame](weakley-conjecture-4.md#multiples-of-sixteen) |

## Diagonal coverage on a Cartesian grid

Let $C,R$ be nonempty finite sets of real coordinates. Suppose each point of $C\times R$ shares a diagonal with one of $g$ points $(u_s,v_s)$. Put $a=\lceil |C|/2\rceil$ and $b=\lceil |R|/2\rceil$. Then

$$a+b\le g+1.$$

If equality holds and $|C|=2a$, the mean of $C$ equals the mean of the $g$ coordinates $u_s$, counted with multiplicity. The transposed statement holds for $R$.

**Proof.** The polynomial

$$P(x,y)=\prod_{s=1}^g\big((y-v_s)^2-(x-u_s)^2\big)$$

vanishes on the grid. For a finite set $Z$ let $L_Z$ take the coefficient of degree $|Z|-1$ in the interpolation polynomial on $Z$. On the monomials of degree below $|Z|-1$ it gives zero, and on those of degrees $|Z|-1$ and $|Z|$ it gives $1$ and $\sum_{z\in Z}z$, respectively. The last identity follows by reducing $t^{|Z|}$ modulo $\prod_{z\in Z}(t-z)$.

If $g\le a+b-2$, choose $i+j=g$ with $0\le i<a$ and $0\le j<b$. Take subsets of $C,R$ of sizes $2i+1,2j+1$. Applying their interpolation functionals successively to $P$ gives zero. Since $P$ has degree $2g$, the result is also the coefficient of $x^{2i}y^{2j}$ in $(y^2-x^2)^g$, namely $(-1)^i\binom gi\ne0$. This proves the bound.

Now let $g=a+b-1$ and $|C|=2a$. Restrict $R$ to any $2b-1$ elements. Write $U=\sum_su_s$ and $V=\sum_sv_s$. The terms of degrees $2g$ and $2g-1$ in $P$ are $(y^2-x^2)^g$ and $2(xU-yV)(y^2-x^2)^{g-1}$. The two interpolation functionals annihilate all terms with $x$-degree below $2a-1$ or $y$-degree below $2b-2$. Only $x^{2a}y^{2b-2}$ and $x^{2a-1}y^{2b-2}$ contribute, giving

$$\binom ga\sum_{x\in C}x=2\binom{g-1}{a-1}U.$$

Dividing gives $\sum_{x\in C}x/(2a)=U/g$, as claimed.

## The four parity grids

Set $k=4h+1$ and label each board axis from $0$ to $2k-1$. Suppose $k$ queens of both colours dominate the board. Let $C_0,C_1$ be the two parity classes of empty columns, and $R_0,R_1$ those of empty rows. Each axis has at least $k$ empty lines.

All four sets are nonempty. For example, if all empty columns have one parity, they consist of all $k$ columns of that parity, and all queens occupy the other parity. Both row parities must then have an empty row, since otherwise all queens have the same row parity too. On each of two empty rows of opposite parity, the $k$ empty-column targets require at least $\lceil k/2\rceil$ queens of their own colour. The two rows require opposite colours, so this exceeds $k$ queens. Transposition handles the row case.

Write $c_i=|C_i|$, $r_j=|R_j|$, $a_i=\lceil c_i/2\rceil$, and $b_j=\lceil r_j/2\rceil$. The grid $C_i\times R_j$ needs diagonal coverage entirely from queens of its colour. Label the parity classes so the less numerous colour covers the two grids with $i\ne j$. If $m$ is its size, the grid bound gives

$$4h+2\le a_0+a_1+b_0+b_1\le 2(m+1).$$

The lower bound holds because $a_0+a_1$ and $b_0+b_1$ are each at least $\lceil k/2\rceil=2h+1$. Since $m\le2h$, all inequalities are equalities. The colours have $2h$ and $2h+1$ queens. In particular

$$a_0+a_1=b_0+b_1=a_0+b_1=a_1+b_0=2h+1.$$

Thus $a_i=b_i$. The majority grids give $2a_i\le2h+2$. After interchanging both sets of labels, write $H$ for the index with $a_H=b_H=h+1$, and $L$ for the index with $a_L=b_L=h$. Equality in the grid bound holds on $C_H\times R_H$ and on both minority grids.

On each axis, the two numbers of empty lines, in the order $(H,L)$, must therefore be one of

$$ (2h+1,2h),\qquad (2h+2,2h-1),\qquad (2h+2,2h). $$

The fourth combination would have only $4h$ empty lines.

## Coordinate sums and parity

Suppose first that an axis has the third profile, say the column axis. The grid lemma applied to $C_H\times R_H$ and $C_H\times R_L$ shows that both queen colours have the same mean column coordinate $t$, the mean of $C_H$. The grid $C_L\times R_H$ gives the same mean for $C_L$. Since $2ht$ and $(2h+1)t$ are integer coordinate sums, $t$ is an integer.

There are $k+1$ empty columns and $k-1$ occupied columns. Exactly one column $w$ contains two queens. Counting all empty column coordinates once and all queen column coordinates with multiplicity gives

$$ (2k+1)t=k(2k-1)+w. $$

Now $k(2k-1)\equiv1\pmod{2k+1}$, so $w\equiv-1\pmod{2k+1}$. No board column from $0$ to $2k-1$ has that residue. Transposition excludes the third profile on the row axis as well.

Each axis now has exactly $k$ empty lines, so no occupied row or column repeats. Let $p$ count minority queens whose column has the parity of $C_H$ and whose row has the parity of $R_L$. Let $q$ count the other minority queens, whose column and row have the parities of $C_L$ and $R_H$. Then $p+q=2h$. The number of queens in the high column parity minus the number in the high row parity equals $p-q$, since the majority queens contribute equally to these counts. It also equals $(k-c_H)-(k-r_H)=r_H-c_H$. This difference is even and has absolute value at most one, so it is zero. Hence $p=q=h$. In particular exactly $h$ minority queens have odd column coordinates.

The sum of the minority column coordinates is even in either remaining column profile. In the first, $|C_L|=2h$, and equality on $C_L\times R_H$ makes this sum equal to $\sum_{x\in C_L}x$. That sum is even because its $2h$ terms all have the same parity. In the second profile, $|C_H|=2h+2$, and equality on both grids using $C_H$ gives both colours a common integer mean as above. The minority sum is $2h$ times that integer. Since precisely $h$ terms of the minority sum are odd, $h$ must be even. This proves the theorem.

## Unequal colour counts when four divides the board order

**Proposition.** Suppose a board of order $n=4m$ admits a half-size cover using both colours in unequal numbers. Then $m\equiv1\pmod4$, the colour counts are $m-1$ and $m+1$, and the queens occupy distinct rows and distinct columns.

**Proof.** Retain the parity-grid notation, with the minority colour on the cross grids. If one column parity has no empty column, all $2m$ queens occupy that parity and all $2m$ columns of the opposite parity are empty. Both row parities must have an empty row, since the queens use both colours. Covering the $2m$ empty-column targets in one empty row of each parity takes at least $m$ queens of each colour, contrary to the unequal counts. Thus all four sets are nonempty by transposition.

Write $d\le m-1$ for the minority size. Summing the bounds on its two grids gives

$$2m\le a_0+a_1+b_0+b_1\le 2(d+1)\le 2m.$$

Both axes have at least $2m$ empty lines. Since $a_0+a_1=b_0+b_1=m$, each axis has exactly $2m$ empty lines and all $c_i,r_i$ are even. Thus each occupied line holds one queen. Equality also gives $d=m-1$ and $a_0+b_1=a_1+b_0=m$, hence $a_i=b_i$ and $c_i=r_i$.

The two cross parity classes contain equal numbers of minority queens, since the numbers of queens in the index-0 column and row parities agree and the majority contributes equally to both. Thus $m$ is odd and each cross class has $(m-1)/2$ queens. The majority grid bounds $2a_i\le m+2$, together with $a_0+a_1=m$, give $\{c_0,c_1\}=\{m-1,m+1\}$. Apply the grid lemma to the minority grid with $m-1$ empty columns. The sum of the minority column coordinates equals the sum of these $m-1$ empty coordinates, which is even. Exactly $(m-1)/2$ minority queens have odd column coordinate. Therefore $m\equiv1\pmod4$, as required.

## Consequences

The monochromatic classification now gives $\gamma(Q_n)=n/2$ for $n\equiv10\pmod{16}$ exactly when $n=10$. Weakley’s Proposition 21 gives independent covers of size $n/2+1$ at orders 90 and 106, and an ordinary cover of that size at 122. Thus

$$\gamma(Q_{90})=i(Q_{90})=46,\qquad \gamma(Q_{106})=i(Q_{106})=54,\qquad \gamma(Q_{122})=62.$$

For these three finite values, Weakley’s monochromatic classification below 238 already suffices. [Weakley, *Queen Domination of Even Square Boards*](https://doi.org/10.37236/10617) · [Monochromatic classification, Theorem 3](queen-domination-half-bound.tex#L98)

Together with the result here, the [classification for $n\equiv6\pmod8$](queen-domination-half-bound.tex#L756), the [proof for all $4$ modulo $8$](bichromatic-odd-quarter-frames.md), and the [proof for $18$ modulo $32$](bichromatic-odd-half-frames.md) leave two progressions unresolved: multiples of eight and orders congruent to two modulo 32.

At any remaining order congruent to two modulo 32, a hypothetical bichromatic half-size cover has an additional [axis symmetry](bichromatic-odd-half-frames.md). After orienting the high empty parity classes to be even, either the empty rows have exactly the same indices as the empty columns, or reflecting the rows in the board midpoint gives those columns translated by one.

At 130 the [concentric-square argument](q130-concentric.md) excludes one of the two majority diagonal-count patterns. The [17-element square argument](q130-peak.md) excludes the other. Thus every 65-queen cover at 130 is monochromatic. In particular every order greater than four in the known list of even boards attaining the half-size bound now satisfies Weakley’s conjecture. A counterexample would give a new order at which the ordinary domination number equals half the board size.
