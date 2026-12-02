# Orders congruent to eight modulo sixteen

**Theorem.** For every $n\equiv8\pmod{16}$, $Q_n$ has no dominating set of $n/2$ queens. In particular $\gamma(Q_n)\ge n/2+1$.

**Finite result.** At $n=88,104,120$, the ordinary and independent domination numbers both equal $n/2+1$.

We use board indices $0,\ldots,n-1$, with $n=8h$ and $h\ge3$ odd. The [monochromatic classification](queen-domination-half-bound.tex#L98) rules out a monochromatic half-size set at every multiple of eight. Suppose a bichromatic half-size set exists. Its queens occupy distinct rows and columns by the [empty-line reduction](bichromatic-eight-unequal.md). Each residue modulo four occurs exactly $h$ times in each empty axis by the [balanced-grid argument](bichromatic-eight-balanced.md). About the board midpoint, the empty axes are symmetric and the full difference and sum multisets coincide and are symmetric about zero. [Midpoint and label symmetries](bichromatic-eight-means.md)

## The radius representation

Transpose so that the empty columns have at least the span of the empty rows. Let $a,b$ be twice their respective maximum distances from the midpoint. These odd integers satisfy $4h-1\le b\le a\le8h-1$, since each axis contains $4h$ distinct empty coordinates. Put $d=(a-b)/2$, $M=(a+b)/2$. There is a set $P\subseteq[d,M)\cap\mathbb Z$ of $2h$ indices, including $d$, with exactly $h$ of each parity. The common label multiset is the multiset union of $P$ and $-P$. The doubled empty coordinates are the pairs $\pm x_p,\pm y_p$, where

$$
 x_d=a,\qquad x_p=2p-b\quad(p\ne d),\qquad y_p=2p-a .
$$

For $a>b$ these are the projections on the two axes in the sole surviving [unequal-span frame](bichromatic-eight-balanced.md#full-frames-in-the-remaining-odd-case). For $a=b$ the same boundary argument gives identical axes, a double zero, and lossless boundary coverage by the distinct lines. Each positive label $p$ projects on the two extreme columns to row coordinates $\pm(p-a/2)$. The boundary corners use zero, so the tangent label $a=M$ cannot occur. This gives the formulas also for $d=0$. The absolute projected coordinates are distinct within each axis.

The projections determine an exact constraint on $P$. The sum of squared centred coordinates on one whole board axis is $B=n(n^2-1)/12$. For each queen, its squared sum and difference add to twice its squared row and column coordinates. Summing, using the common diagonal multiset on one side and the complements of the two empty axes on the other, gives

$$
 \sum_{p\in P}\bigl(4p^2+x_p^2+y_p^2\bigr)=4B=\frac{n(n^2-1)}3 . \tag{1}
$$

## A congruence for the span gap

**Lemma.** Equal spans require $h\equiv3\pmod4$. Unequal spans require $d$ even.

Let $N_r$ count indices $p\equiv r\pmod4$. The diagonal residue counts give $N_0+N_2=N_1+N_3=h$, with $N_0=(h-1)/2$ or $(h+1)/2$. Indeed the two even label residues have $h-1,h+1$ occurrences, and the number in residue zero is $2N_0$. At equal spans the shorter residue is two, so $N_0=(h+1)/2$. For the last assertion, if zero were the shorter residue, the grids of each empty residue class with itself would force the same sum-label mean to equal twice the mean of class zero and twice the mean of class two. Their coordinate sums differ modulo four since $h$ is odd. [Equal-span argument](bichromatic-eight-balanced.md#full-frames-in-the-remaining-odd-case)

The raw row coordinates corresponding to radius index $p$ are $(n-1\pm(2p-a))/2$. Each row residue contains $h$ empty indices, so $N_r+N_{a-r}=h$, with subscripts modulo four. This determines all four counts from $N_0$. For the columns use the same formula with $b$ in place of $a$, replacing the projected pair for $d$ by $(n-1\pm a)/2$. Each column residue must also contain $h$ indices.

For clarity, the finite congruence calculation is given below. Write $w_r=4r^2+(2r-a)^2+(2r-b)^2$. We have $w_{p+4}\equiv w_p\pmod{32}$, since $a+b$ is even. The required energy residue in (1) is therefore

$$
 \sum_{r=0}^3N_rw_r+a^2-(2d-b)^2\equiv n(n^2-1)/3\pmod{32}.
$$

The correction vanishes for equal spans. Enumerate $a,b=1,3,\ldots,15$ modulo 16, using $b=a$ in the equal case. For each permitted $N_0$, set $N_2=h-N_0$, then set $N_{a-r}=h-N_r$ for $r=0,2$. Retain the cases passing the column count and the energy congruence. The resulting sets of gap residues are

| $h\bmod8$ | Equal spans, $d\bmod4$ | Unequal spans, $d\bmod4$ |
|---|---|---|
| 1 | none | 0, 2 |
| 3 | 0 | 0, 2 |
| 5 | none | 0, 2 |
| 7 | 0 | 0, 2 |

Increasing $h$ by eight increases every $N_r$ by four, adding eight projected coordinates to each residue on each axis. It changes the left side of the congruence by $4\sum_r w_r\equiv0\pmod{32}$, since $w_r\equiv4r^2+2\pmod8$. Its right side is unchanged modulo 32 as well. Changing either radius by 16 preserves all the tests. Thus four choices of $h$ suffice for all orders. The table is reproduced by the verifier with the option $\texttt{--residues-only}$. [Exact calculation](../code/frame/check_odd_eighth_frames.py)

For unequal spans of even gap, the [variance and mixed-moment argument](bichromatic-eight-balanced.md#the-exceptional-rectangle-for-even-delta) gives $2h\mid d^2$ and $0<d<2h$. In brief, replacing $d$ in $P$ by $M$ expresses the two projected axes using the same $h-1$ even and $h+1$ odd indices. Equality of the two parity variances makes the two subgroup means sum to $M$. Their denominators divide the consecutive integers $(h-1)/2,(h+1)/2$, so both means are integers. The mixed moment on their parity grid now gives the divisibility. The endpoint $d=2h$ would leave all $4h$ central rows empty. The diagonal labels would then force every occupied column to lie among the $4h-2$ central columns.

If $h$ is squarefree, the unequal-span contradiction follows immediately. From $h\mid d^2$ we get $h\mid d$, and from odd $h$ and even $d$ we then get $2h\mid d$, contradicting the strict bound.

For general odd $h$, the [reflection argument for even displacements](bichromatic-eight-balanced.md#excluding-the-last-even-displacement) finishes the unequal-span case. The two smaller residue squares in one parity grid force its empty row sets to be reflections of its empty column sets. Reflecting the whole parity grid then leaves its differences fixed. Its perimeter forces one odd sum class to overlap a nonzero translate in $h-1$ of its $h$ entries. This makes the odd labels a single progression on the positive side, from $e$ to $(2h-1)e$ at step $2e$, with $e$ odd and $e>d$. The board bound gives $e\le3$, hence $d=2$, contradicting $2h\mid d^2$ for $h\ge3$.

Thus only equal spans remain for odd $h\ge3$, and the congruence lemma requires $h\equiv3\pmod4$.

## Excluding equal spans

Let $g=2h$. Here the common empty axis is symmetric about zero in board-centred coordinates, and each diagonal family contains precisely one repeated label, a second zero. Choose the empty parity set

$$T=\{p-a/2:p\in P,\ p\ {\rm even}\}\ \cup\
       \{a/2-p:p\in P,\ p\ {\rm odd}\}.$$

The $g$ entries have mean $t\ne0$. Indeed their sum is the sum of the even members of $P$ less the sum of its odd members, which is odd because $h$ is odd. On $T\times T$ the available difference set $D$ consists of the $g-1$ distinct even labels, and the sum set $H$ consists of the $g$ odd labels. Both sets are symmetric about zero. A difference of two entries of $T$ is even, and their sum in board-centred coordinates is odd.

Translate each axis by $-t$, writing $K=T-t$. The differences are unchanged. Add one auxiliary sum to obtain the multiset $S=(H-2t)\mathbin{\dot\cup}\{2gt\}$ of size $g+1$. Its total is zero. The [degree-six calculation](bichromatic-even-square-one-repeat.md) gives $p_3(K)=p_3(S)=0$, where $p_r$ denotes the sum of $r$th powers. For this application $g\ge6$ is even.

We show that $K=-K$ and $S=-S$. For odd $5\le r\le g+1$, assume that all lower odd power sums vanish. Use the polynomial with roots $D$ in $y-x$ and $S$ in $y+x$. It vanishes on $K\times K$. Multiply by each monomial of degree $r-2$ and apply the leading-coefficient interpolation functionals on the two axes. Products of lower moments of total odd weight $r$ vanish, and $D=-D$. As in the [square-grid interpolation formula](bichromatic-sharp-squares.md), the remaining equations are

$$
 v_j p_r(K)=b_j p_r(S),\qquad g+1-r\le j\le g-1,
$$

where $v_j=c_{j+r}+c_j$, $c_j=[z^j](1-z)^{g-1}(1+z)^{g+1}$ and $b_j=[z^j](1-z)^{g-1}(1+z)^{g+1-r}$. The two vectors are independent. Indeed with $N=2g-r$ the $b_j$ satisfy

$$ (j+1)b_{j+1}+(N-j+1)b_{j-1}=(2-r)b_j . $$

Substituting $v$ into the left side minus the right side gives $r(e_j-e_{j+r+1})$, where $e_j=c_j-c_{j-1}$ and $e_{2i}=e_{2i+1}=(-1)^i\binom gi$. The latter follows by expanding $(1-z^2)^g(1+z)$. At $r=5$ the two terms have opposite signs at an interior index. At odd $r\ge7$ there are at least four consecutive interior indices, hence at least two distinct values of $i=\lfloor j/2\rfloor$. The binomial magnitudes at $i$ and $i+(r+1)/2$ agree for at most one such $i$. Thus $v$ fails the recurrence on the interval. The $b_j$ cannot all vanish there since consecutive zeros propagate to $b_0=1$. Both moments must vanish. Newton's identities now give the two claimed symmetries.

Put $w=2t$. Returning to board-centred coordinates, $T=w-T$ and $H\mathbin{\dot\cup}\{(g+1)w\}$ is symmetric about $w$. Since $H=-H$ and $w\ne0$, this determines the entire set:

$$ H=\{(1-g)w,(3-g)w,\ldots,(g-1)w\}. $$

Indeed its translate $H+2w$ and $H$ differ as multisets by deleting $(1-g)w$ and adding $(1+g)w$. The displayed progression has this difference, and a finite multiset difference invariant under a nonzero translation is zero. Since $g$ is even and every member of $H$ is odd, $w$ is an odd integer.

The map $(x,y)\mapsto(w-y,w-x)$ preserves $T\times T$ and fixes differences. Thus this square remains covered by $D$ and the $g-1$ sums in $H\cap(2w-H)$. After translating to the grid mean, the [sharp even-square lemma](bichromatic-sharp-squares.md#diagonal-coverage-of-an-even-sided-square-grid) identifies $D$ with $(H\cap(2w-H))-w$, the even multiples of $w$ from $-(g-2)w$ to $(g-2)w$. The full physical label set consists of the consecutive multiples of $w$ from $-(g-1)w$ to $(g-1)w$, with a second occurrence of zero.

If $|w|\ge3$, the identity $2y=s+d$ puts all occupied raw rows in a single residue modulo $|w|$, since $|w|$ is odd. That residue contains fewer than $4h$ board rows. If $|w|=1$, every occupied row is a half-integer in $[-(g-1),g-1]$, an interval containing only $2g-2=4h-2$ such coordinates. Both cases contradict the $4h$ distinct occupied rows. The small order $h=1$ has $\gamma(Q_8)=5$ by [Weakley, Proposition 21](https://doi.org/10.37236/10617). This proves the theorem.

## Exact finite exclusions

For fixed radii $a,b$, introduce a Boolean variable for each index $d\le p<M$. Require selection of $d$, exactly $h$ selected indices per parity, distinct absolute projections on each axis, and $h$ empty indices in every raw coordinate residue on each axis. For selected $p,q$, the cell with doubled coordinates $(x_p,y_q)$ must be covered. This requires at least one of $\lvert x_p-y_q\rvert/2,\lvert x_p+y_q\rvert/2$ to be selected. Symmetry gives the same pair of options for all sign choices. Finally impose (1) with a binary adder on the selection variables. Every half-size cover would satisfy this formula at its own radii.

The verifier enumerates **all** ordered choices $a\ge b$ in the stated interval, including equal spans. It serializes one CNF per radius pair, solves it using CaDiCaL and checks the resulting proof using DRAT-trim. Each digest below hashes the concatenated **binary** SHA-256 digests of the CNF files, ordered by increasing $a$, then increasing $b$. The exact radius search does not require the congruence table or the divisibility lemma.

| Order | Verified UNSAT formulas | Aggregate CNF SHA-256 |
|---|---:|---|
| 88 | 276 | ffa43cfe157711c7a297ee0516c730bd35ef05f58193ac2981fb63fd3a4b217d |
| 104 | 378 | eb6631cb50215ad1c9819356cd5185518a42819296d0c523fa5ff1b62901c0ee |
| 120 | 496 | 62f82940ef2032720477f644b615c686347451f499920851eb19ed0f52699a25 |

From the repository root run the following with PySAT installed and the repository's CaDiCaL and DRAT-trim binaries built.

~~~sh
python code/frame/check_odd_eighth_frames.py
~~~

The ordinary domination number is at least $n/2+1$ at these orders. Weakley's independent upper bound of $n/2+1$ applies through $n=120$. Since every independent dominating set is a dominating set, the ordinary and independent numbers coincide at 45, 53 and 61. [Weakley, Proposition 21](https://doi.org/10.37236/10617)
