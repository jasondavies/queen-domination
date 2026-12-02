# Excluding the two concentric residue squares

**Proposition.** Write $n=4m+2\equiv2\pmod{32}$ and $h=m/2$. In the [residue normalization](bichromatic-odd-half-quarters.md), a bichromatic half-size cover cannot have $(d_0,s_0)=(h-1,h+2)$. The other possible pair is $(h+1,h)$.

Orders 2 and 34 are already resolved. Assume $m\ge16$. On each axis let $H$ denote the $m+1$ high empty coordinates and $L$ the $m$ low empty coordinates. The minority has $m$ queens. Its diagonals cover each high-by-low grid. All queens occupy distinct rows and distinct columns. In the proposed pattern the two odd residue squares of side $h$ each use at most $h-1$ differences of residue zero and $h-1$ sums of residue two. The [two-square lemma](q130-concentric.md) gives a common centre. The radii of the two squares differ because their endpoints lie in different classes modulo four. In coordinates about the common centre the two low axis sets coincide and are symmetric. The centre coordinates on the board are odd integers, since they are midpoints of odd endpoints congruent modulo four. Thus the low coordinates are even and the high coordinates odd after translation.

## Reflection in the shorter axis

Suppose $F,G$ are monic of degree $m$, $m$ even, and $F(y-x)G(y+x)$ vanishes on $L\times H$, where $L=-L$, $|L|=m$, $|H|=m+1$. Then $F=G$. Indeed subtract the polynomial obtained by reflecting $x$. If the first unequal coefficient of $F,G$ is in degree $m-r$, the top homogeneous part of the difference is proportional to
$$
(y^2-x^2)^{m-r}\big((y+x)^r-(y-x)^r\big).
$$
For odd $j$ in $[m-r,m-1]$, interpolation on $j+1$ columns and $2m-r-j+1$ rows gives $[z^j](1-z)^{m-r}(1+z)^m=0$. For $r=1,2$ the odd part of this polynomial is respectively $z(1-z^2)^{m-1}$ or $2z(1-z^2)^{m-2}$, with nonzero coefficient at $m-1$. For $r\ge3$ the range includes $m-3,m-1$. Two coefficients two places apart cannot both vanish, by the [three-term recurrence](bichromatic-wide-frames.md). This proves the assertion.

Apply the assertion with the low columns, then transpose the grid with the low rows. Transposition negates the differences and preserves the sums. Thus the two minority label multisets coincide and are invariant under negation. They are sets, since two extreme high columns need $2m$ distinct lines if the high span is longer. If the low span is at least as long, its two extreme rows require at least $2(m+1)-2=2m$ distinct lines, allowing for the two possible corner-to-corner lines.

Both high axis sets can now be enlarged by reflection in zero. Each enlarged grid has at most $m+2$ high coordinates by its perimeter. Since all high coordinates are odd, the symmetric hull has even size, so it has exactly $m+2$ elements. Each axis omits one point of its hull. The next argument will also be used when the high coordinates are even and the hull has size $m+2$.

## The two possible spacings

Suppose about integral axis origins that the low sets coincide and are symmetric, the reflected high hulls both have $m+2$ coordinates of the opposite parity, and the $m$ minority labels form one symmetric set for the two families. Suppose the origins on the original two axes have the same parity, so the minority labels are odd. Write $B=\max L$ and $A$ for the radius of one high hull. Its wide grid against $L$ has $A>B$ and uses all its boundary incidences. The [wide-rectangle progression argument](bichromatic-wide-frames.md) gives the positive minority labels and the axes explicitly, with $\delta=A-B$:
$$
P=\{\delta,3\delta,\ldots,(m-1)\delta\},\qquad
L=\{\pm(p-A):p\in P\},\qquad
H^*=\{\pm A\}\cup\{\pm(p-B):p\in P\}.
$$
In particular $\delta=\min P$ is the same on both axes, and so is $H^*$. Each minority coordinate, half the sum or difference of two odd multiples of $\delta$, is divisible by $\delta$. The $m$ distinct minority columns and $n=4m+2$ give $m\le\lceil n/\delta\rceil$. Since $\delta$ is positive and odd, it is 1 or 3.

If $\delta=3$, the radius $A$ cannot be divisible by three. Otherwise $B$ and all $m+1$ high empty columns would also be divisible by three, besides the $m$ distinct minority columns. The high hull splits equally between residues 1 and 2 modulo three, so both residues occur on both high axes after one omission. Write $d_i,s_i$ for the distinct majority labels by residue modulo three. Sum the four perimeter inequalities on the high-by-high grids with axis residues in $\{1,2\}$. Their right sides total $4(m+1)-8=4m-4$, while the left sides total $\sum(d_i+s_i)+d_0+s_0$. This gives $d_0+s_0\ge2m-6$. A majority queen contributes at most once unless both its coordinates are multiples of three. There are at most $\lceil n/3\rceil-m$ such columns available. Thus $2m-6\le1+\lceil(4m+2)/3\rceil$, impossible for $m\ge16$.

## The interval case

Let $\delta=1$. The averages of pairs of positive labels, allowing equal labels, include every integer in $[1,m-1]$. Neither $A$ nor $B$ can be such an average, since this would repeat one of the coordinates in the formulas for $L$ or $H^*$. Hence $B\ge m$. Put $p=A-m\ge1$ and $I=[p,p+m]\cap\mathbb Z$. On each axis the full empty set is $I\cup(-I)$ with one index deleted. Indeed, on the positive side the high hull is $p,p+2,\ldots,A$ and the low set is $p+1,p+3,\ldots,A-1$. The two axes may omit different indices.

The minority coordinates are bounded by $m-1$ in absolute value. Consequently their $m$ distinct columns belong to $[-p+1,p-1]$ together with at most the one deleted point. Hence $2p\ge m$.

Let $K=\{-m,-m+2,\ldots,m\}$ and let $a,b$ count its missing difference and sum labels respectively. There are at most $a$ majority difference occurrences outside $K$, and at most $b$ majority sum occurrences outside $K$. For a missing difference of magnitude $r\le m$, the two squares $I^2,(-I)^2$ supply $2(m+1-r)$ distinct sum labels before the deletions. Removing one column and one row loses at most two. All these sums have magnitude at least $2p+r$. If $r=0$ and $2p=m$, at most two are in $K$, still forcing at least $2m-2>m+1$ majority sums outside $K$. Thus zero cannot be missing. The same argument for a missing sum uses $I\times(-I)$ and $(-I)\times I$, with disjoint positive and negative differences. We obtain
$$
 b\ge 2(m-|d|)\quad (d\in K\text{ missing as a difference}),\qquad
 a\ge 2(m-|s|)\quad (s\in K\text{ missing as a sum}).
$$
If $a>0$, some missing magnitude is at most $m-2\lfloor(a-1)/2\rfloor$. Thus $b\ge2a-4$, which also holds at $a=0$. Likewise $a\ge2b-4$. It follows that $a,b\le4$ and every missing magnitude is at least $m-2$.

Let $q_D\le a$ and $q_S\le b$ count the majority queens whose difference or sum label, respectively, lies outside $K$. Let $q$ count the majority queens with at least one label outside $K$. Then $q\le q_D+q_S\le a+b\le8$. Retain all $m$ minority queens and those majority queens whose two labels belong to $K$. These $N=2m+1-q$ queens all have both labels in $[-m,m]$. Among the $m+1-q_D$ majority differences in $K$, all $m+1-a$ present members of $K$ contribute one occurrence each, leaving $a-q_D\ge0$ additional occurrences of square at most $m^2$, while each of the $a$ absent members removes at least $(m-2)^2$. Add the $m$ odd minority differences once each. Discarding from the counted majority differences those belonging to queens whose sum lies outside $K$ can only decrease the square sum. Thus
$$
 \sum t^2\le \sum_{i=-m}^m i^2+a\bigl(m^2-(m-2)^2\bigr)-q_Dm^2
$$
over these $N$ queens, and the same bound with $b,q_S$ holds for $\sum s^2$. Averaging the two bounds via $2(x^2+y^2)=(y-x)^2+(y+x)^2$ and using $a+b\le8$ and $q_D+q_S\ge q$ yields
$$
 \sum(x^2+y^2)\le \sum_{i=-m}^m i^2+16(m-1)-\frac{q}{2}m^2.
$$
On the other hand, distinct integer coordinates on both axes give $\sum(x^2+y^2)\ge N(N^2-1)/6$, using the $N$ closest integers to zero on each axis. Six times the difference between the lower and upper bounds is
$$
 F_q(m)=4m^3+(6-9q)m^2+\bigl(6(q-1)^2-100\bigr)m+(1-q)^3-(1-q)+96.
$$
For $m\ge16$ and $0\le q\le8$, we have $\partial F_q/\partial q=-9m^2+12(q-1)m-3(q-1)^2+1<0$, so $F_q(m)\ge F_8(m)$. Writing $t=m-16\ge0$,
$$
 F_8(m)=4t^3+126t^2+1154t+2352>0.
$$
The [symbolic checker](../code/frame/check_odd_half_symmetry.py) verifies the identity $F_q(m)=6(\mathrm{lower}-\mathrm{upper})$, the derivative sign, and the expansion of $F_8(m)$. This contradiction excludes the remaining spacing and thus the enlarged high hull.
