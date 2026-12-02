# Boards of order four times an odd number

**Theorem.** Suppose $m>1$ is odd. Every dominating set of $2m$ queens on $Q_{4m}$ is monochromatic. In particular
$$
 \gamma(Q_{84})=i(Q_{84})=43,\quad \gamma(Q_{100})=i(Q_{100})=51,\quad \gamma(Q_{116})=i(Q_{116})=59.
$$
More generally, for every $n\equiv4\pmod8$ with $20\le n\le116$, the theorem and the monochromatic classification give $\gamma(Q_n)=i(Q_n)=n/2+1$ using Weakley's independent upper bounds. The small orders give $\gamma(Q_4)=2$, $i(Q_4)=3$, $\gamma(Q_{12})=6$ and $i(Q_{12})=7$. At $n=132$ his ordinary upper bound gives $\gamma(Q_{132})=67$. At order $124$, the lower bound of $63$ and the explicit 63-queen placement give $\gamma(Q_{124})=63$. [Placement at order 124](../data/frame/q124_63.json) · [Weakley, Proposition 21](https://doi.org/10.37236/10617) · [Monochromatic classification](queen-domination-half-bound.tex#L100)

The case $m\equiv3\pmod4$ is proved separately. [Proof for orders 12 modulo 16](bichromatic-wide-frames.md)

For $m\equiv1\pmod4$ we first derive $m\mid(A-a)^2$ with $0<A-a<m$ from an explicit description of the empty coordinates and occupied diagonal labels. The last section excludes the remaining nonsquarefree values of $m$ by reducing those coordinates modulo a prime.

## A rectangle with one more column than rows

Let $g$ be an odd positive integer. Suppose $X,Y$ are finite real coordinate sets of sizes $g+1,g$, and $D,S$ are sets of $g$ difference and $g$ sum labels covering $X\times Y$ diagonally, with difference $y-x$. Translate $X$ to have mean zero, adjusting the labels. Then
$$
 X=-X,\qquad D=S.
$$
Indeed pair labels to obtain $g$ points. The [grid mean identity](bichromatic-half-bound-mod16.md) gives equal sums for $D$ and $S$ in these coordinates. Compare the interpolation functionals for $(X,Y,D,S)$ and $(-X,Y,S,D)$ as in the [square-grid argument](bichromatic-sharp-squares.md). At weight $r$, multiply the covering polynomial by $x^a y^{r-1-a}$, $0\le a\le r-1$. The base exponents of the functionals are $g,g-1$. If all lower moments agree under this reflection, then for odd $j=g-a$ we obtain
$$
 {\bf1}_{r\text{ odd}} c_{j+r}p_r(X) - f_j\big(p_r(D)-p_r(S)\big)=0,
$$
where $c_j=[z^j](1-z^2)^g$ and $f_j=[z^j](1-z)^{g-r}(1+z)^g$. For odd $3\le r\le g$ the odd indices are exactly $g,g-2,\ldots,g-r+1$ of the square-grid proof, which proves linear independence of the two coefficient vectors. For $r=2$, $f_g=2(-1)^{(g-1)/2}\binom{g-2}{(g-1)/2}\ne0$. For even $r\ge4$ the coefficient recurrence in that proof shows $f_g,f_{g-2}$ cannot both vanish. Newton's identities now give the assertions. For $g=1$ they follow immediately from the mean identities.

**Span lemma.** Write $K=X=-X$, $L=D=S$, and assume $g\ge3$. Let $A>a$ be the two largest positive members of $K$. The span $w$ of $Y$ is either $2A$ or $A+a$. If $w=2A$, then $Y$ is a translate of $K$ with one interior member deleted.

Translate $Y$ to have minimum 0. At its two extreme rows $0,w$, each positive column radius gives one opposite-column pair of targets. A single label can cover at most one such pair on each row. If $w>2A$, no label can serve both rows, so the $g+1$ pairs cannot all be covered. At $w=2A$, only the label $A$ can serve two pairs. All $g$ labels must therefore hit an extreme row. For each interior row $y$, a label $y+A$ or $y-A$ is necessary to cover its extreme columns. To hit either extreme row within the column span then requires $y-A\in K$, using $K=-K$. The two endpoints also satisfy this condition.

Suppose $w<2A$. Each $y\in Y$ requires a label $y+A$ or $y-A$. No such label serves two rows, so this gives a bijection between the rows and labels. If $w<A+a$, a label matched to $y$ can serve radius $a$ on at most one row, at distance $A-a$ from $y$. The sign of its $A$-shift determines which possible neighbour it serves. Every row requires a label at radius $a$, giving a permutation of $Y$ all of whose steps have length $A-a$. The graph on the real line joining points a fixed positive distance apart is bipartite on each component, so every cycle of this permutation has even length. This contradicts odd $|Y|$.

Conversely at least one label must serve a pair on both extreme rows. It belongs to $K\cap(w+K)\subseteq[w-A,A]$. Its match on the extreme columns places it outside the open interval $(w-A,A)$, so it is $w-A$ or $A$. In either case $w-A\in K$. Since $w<2A$, this gives $w\le A+a$. This proves the lemma.

## The complete empty-column set after reflection

Let $n=4m$, $k=2m$, $M=4m-1$, and suppose a mixed $k$-queen cover exists. We may assume $m\equiv1\pmod4$ and $m\ge17$. Orders $4m$ with $1<m\le13$ in this congruence class are $20,36,52$, whose established ordinary domination numbers exceed $2m$. [Neuhaus, orders 20 and 36](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf) · [Chan, order 52](https://hexagonmath.org/pdf/2611.01169v1)

Use the [balanced-colour reduction](bichromatic-balanced-colours.md). The empty row parity sets $R_0,R_1$ have size $m$ each. There are $m+1$ empty columns of the high parity and $m-1+e$ of the low parity, where $e\in\{0,1,2\}$ is the number of excess occupied column occurrences. The high class and both colours of queens have a common integer column mean $t$. Centre the columns at $t$, retaining the original row indices. The one-more-column lemma proves that the high class is symmetric and within each colour the sum and difference label sets coincide. These labels are all distinct within their respective families. Thus the full label set $L$ also covers $X\times R$ where $R=R_0\cup R_1$ and $X$ is the union of the true empty-column set $C$ with $-C$. The grid bound gives $|X|\le k+2$. The high class is unaltered.

The sums $S_j=\sum R_j$ satisfy $S_0+S_1=mM$, and $R_0$ and $R_1$ have equal variances. All occupied rows are distinct and their mean is $M/2$. The mean of the full label set $L$ is therefore $M/2$.

If $|X|=k$, then $C=X$ and $e=0$. All occupied columns are singly occupied and both empty and occupied columns sum to zero about $t$, contradicting $t\ne M/2$. If $|X|=k+1$, then $0\in X$, since $X=-X$. Write $X=\{0\}\cup(\pm U)$ with $|U|=m$ and $U>0$. Coverage at zero shows $L=R$. Each queen row is the mean of its two labels and thus lies between the extremes of $R$. Consequently the board endpoints $0,M$ are in $R$. Both $U$ and $M-U$ belong to $R$ by coverage at those endpoints. No radius equals $M$, since only the two endpoint rows could then be covered at that radius. Any radius $u>M/2$ pairs each member of $R$ below $M/2$ with a member above it at distance $u$, and conversely. There can only be one such radius as it equals the difference of the two groups' means. Thus $U$ can contain at most one pair summing to $M$. The inclusion
$$
 \{0,M\}\cup U\cup(M-U)\subseteq R
$$
and $|R|=2m$ force exactly one such pair and equality. In particular $R=M-R$. With $u$ its unique large radius, $R=H\cup(u+H)$ for the $m$ lower rows $H$, and $H=M-u-H$. Since $m$ is odd the centre of $H$ is integral, so $u$ is odd.

If $e=1$ here, $C=X$ and the repeated occupied column's board index $w$ satisfies $(2k+1)t=kM+w$. Since $kM\equiv1\pmod{2k+1}$, no board index qualifies. Thus $e=0$ and $C=X\setminus\{z\}$ with nonzero signed $z$. Summing all columns gives $z=k(2t-M)$. All radii are less than $M$ because $U\subset R$ and $M\notin U$, so $|z|=k$. Hence $u=k$ is even, a contradiction.

We conclude that $|X|=k+2$, with no zero and exactly $m+1$ members in each of its two symmetric parity classes. Let $Z$ be the $2-e$ signed coordinates adjoined to $C$, and $W$ the multiset of $e$ excess occupied column coordinates, all centred at $t$. Summing all columns gives
$$
 \sum Z+\sum W=k(2t-M).
$$
Each term has absolute value at most $(M+|2t-M|)/2$, since even an adjoined coordinate is the negative of a board coordinate. As there are two terms altogether, $|2t-M|\le M/(k-1)<3$. Reflect the board columns if necessary so that $t=k-1$. Thus every radius is at most $k$. If the largest is $k$, then $-k$ is off-board and was adjoined. The other term in the displayed sum must be zero. As $0\notin X$, it is the unique excess occupied occurrence, at the centre column.

## Comparing the two column radii

Let $A>a$ be the largest radii of the two column parity classes, and let $A'$ be the second-largest radius of the class containing $A$. Each row class is covered against both column classes by the respective common label sets of size $m$. The span lemma shows both row classes have the same span $w=A+A'\le2a$. Their minima have opposite parity and differ, so the two extreme rows of the full frame have opposite parity. Write their midpoint as $c$ and their difference as $W$. Put $B=W/2$.

The full $X\times R$ frame is wide and lossless: $A>B$ since otherwise the two extreme rows would require $2(k+2)$ hits and at most two lines could hit both. The $4k$ boundary targets exhaust the $2k$ lines, each of which hits a vertical side and an open horizontal side. In coordinates centred at $c$ on the row axis, the two corner labels $\pm(A-B)$ are forced since the alternative is tangent at its corner. In particular the positive label $A-B$ hits the upper side at column $A-2B=A-W$. Hence $W-A\in X$. Since $W\ge w>A$ and $W-A$ has the parity opposite to $A$, we have $W\le A+a$.

Whenever $R$ is symmetric about the board row midpoint, so is $L$. Indeed the argument antisymmetrizing the full covering polynomial uses only $|X|\ge k$, $|R|=k$, this row symmetry, and equality of the two full label families of mean $M/2$. The resulting symmetric, lossless $X\times R$ frame cannot be realized by queens, by the arithmetic-progression and sum-of-squares argument for orders 12 modulo 16. We use this contradiction below. [Full-label symmetry and the wide-frame contradiction](bichromatic-wide-frames.md)

### When $w=2a$

Write $K$ for the symmetric column class of radius $a$. The equal-span conclusion gives $R_j=z_j+(K\setminus\{h_j\})$, where $|h_j|<a$ and $z_j$ is integral. Equal row variances yield $h_0^2=h_1^2$. Summing both row sets gives $m(z_0+z_1-M)=h_0+h_1$. If $h_1=-h_0$ this implies board reflection and the preceding contradiction. Otherwise $h_0=h_1=h\ne0$ and $m\mid h$. Since $a<A\le2m$, we have $h=\pm m$, so all coordinates of $K$ are odd.

For the grid $K\times R_j$, centre rows at $z_j$. Every label is used at an extreme row, including zero at both, by the equal-span proof. For every positive $r\in K$, $r<a$, the upper side needs one of $a\pm r$ and the lower side one of $-a\pm r$. If both $r,-r$ belong to the actual row set, their extreme-column targets force opposite signs in these two choices. At $r=|h|$, the choices either sum to zero or both signs point to the surviving row $-h$, giving sum $-2h$. Thus the colour's label sum is $mz_j$ or $mz_j-2h$, and in the former case the pool is symmetric about $z_j$. Exactly one of the colours has a symmetric pool, since the full label sum is $mM$ and $m(z_0+z_1)=mM+2h$.

Let $z_*$ be that pool's centre. It also covers the other row class, centred at $z'$, on the larger symmetric column set $K_A$ of radius $A$. The pool remains valid when those rows are reflected about $z_*$. The row $z_*$ itself cannot occur, since it would require $m+1$ signed column coordinates in a symmetric pool of $m$ labels. The union with the reflected rows therefore has even size at least $m+1$, and the grid bound gives at most $m+1$. The [sharp-square lemma](bichromatic-sharp-squares.md) identifies the completed rows as $z_*+K_A$. The missing row is an endpoint since the true span is less than $2A$.

Reflect the rows if necessary so the missing endpoint is $+A$ in centred coordinates. Setting $s=z_*-z'$, we find
$$
 K=(s+K_A)\setminus\{s+A\}\cup\{h\},\qquad h=A-ms.
$$
Thus $m\mid A$ and $A$ is even, so $A=2m$. Either $s=1$, $h=m$ or $s=3$, $h=-m$. The smallest coordinate on the right is $s-2m$ (as $m\ge17$), so $a=2m-s$. For $s=1$ the larger row centre is $2m+1$, since $z_0+z_1=M+2$. Its upper endpoint is $4m$, outside the board.

For $s=3$, let $P(Z)=\sum_{u\in K_A}Z^u$. Reflection of $K$ about zero gives
$$
 (Z^3-Z^{-3})P(Z)=Z^{2m+3}-Z^{-2m-3}+Z^m-Z^{-m}.
$$
Grouping terms into pairs of exponent difference $3(m+1)$ gives
$$
 K_A=[-2m,m-3]_6\ \cup\ [3-m,2m]_6,
$$
where the subscript is the step. The two progressions cannot overlap since their Laurent coefficients add and $P$ has no repeated coordinate. If $3\mid m$ they do overlap. Otherwise they avoid multiples of three, as do $K$ and $h$. Since $K=-K$, each nonzero residue modulo three contains $(m+1)/2$ of its members.

For each colour consider its coverage of $K\times(K\setminus\{h\})$ in the translated coordinates. Fix a nonzero row residue $y$ and either nonzero column residue. One of the two diagonal labels is zero modulo three and the other is $-y$ modulo three. When the chosen row class has $(m+1)/2$ elements, the perimeter bound requires at least $m-1$ diagonal occurrences. The two slopes draw from different residues of the same $m$-element pool, so at most one member lies in the third residue. The other row class has $(m-1)/2$ rows against $(m+1)/2$ columns. Since the side lengths differ by one, the perimeter-tight coefficient test raises the bound from $m-2$ to $m-1$. Thus at most one pool member lies in each nonzero residue. At least $m-4$ queens per colour have both centred labels divisible by three, so their original column indices are congruent to the common column origin $t$ modulo three. Together they require $2m-8>\lceil4m/3\rceil+1$ such occurrences for $m\ge17$. This exceeds the board capacity since the centre column accounts for the sole repeat. This rules out $w=2a$.

### When $w<2a$

Put $D=A+a$ and $C=A-a$. On either row class every label matches exactly one row at radius $A$ and every label of the other colour matches exactly one row at radius $a$, by strictness of the two spans. Thus each colour's labels give a perfect matching between $R_0$ and $R_1$: the two rows of a matched pair differ by $C$ or $D$.

If $W<D$, only distance $C$ occurs. The graph on the real line with edges of length $C$ is a disjoint union of paths on these finite row sets, so its perfect matching is unique. Thus the two colour matchings coincide. For a pair of centre $u$, the two rows are $u\pm C/2$ and the two labels are $u\pm D/2$, because the distances $A,a$ exchange their roles. Write $H$ for the $m$ pair centres, counted with multiplicity. Its extreme midpoint is $c$ since $R=H\pm C/2$. All $|u-c|\le(W-C)/2<D/2$. The upper-side hits of the positive labels and the lower-side hits of the negative labels each give exactly the positive interior column radii. Consequently
$$
 \{|u-c+(D-W)/2|:u\in H\}=\{|u-c-(D-W)/2|:u\in H\}
$$
as multisets. As $(D-W)/2>0$, equality of their even power sums shows inductively that all odd power sums of $H-c$ vanish: the leading odd power of $v$ in $(v+e)^{2j}-(v-e)^{2j}$ is $4je\,v^{2j-1}$. Hence $H$ and $R$ are symmetric about $c$, and $c=M/2$ by the row mean. This gives the wide-frame contradiction above.

It remains that $W=D$. Translate the lower extreme row to zero. The only possible row pair at distance $D$ is then $0,D$. The global corner labels $A$ and $a$ are forced, and they both match $0$ and $D$ in their respective colours. Removing those endpoints leaves only edges of distance $C$, again forcing identical matchings on the remaining rows. About the frame midpoint $D/2$, the exceptional pair contributes rows $\pm D/2$ and labels $\pm C/2$. Each other pair has a signed centre $u$, rows $u\pm C/2$ and labels $u\pm D/2$. Here $|u|<a$ since these rows are strictly interior. The horizontal-side hits of the regular labels give the radii $|u|$, alongside the exceptional radius $a$ and the outer radius $A$. Denote the set of regular centres by $T$. These hits cannot repeat or be zero. In coordinates with lower row zero the complete lists read
$$
 \begin{aligned}
 X&=\{\pm A,\pm a\}\cup(\pm T),\\
 R&=\{0,D\}\cup(T+a)\cup(T+A),\\
 L&=\{a,A\}\cup T\cup(T+D).
 \end{aligned}
$$
The $m-1$ members of $T$ have distinct nonzero absolute values less than $a$. Precisely $(m-1)/2$ have either parity, since each column parity contains $m+1$ coordinates and the two large radii have opposite parity. Also $\mu=\sum T/m$ is integral, since it is the difference of the board and frame row midpoints, both half-integers.

Write $e,o$ for the even and odd elements of $\{A,a\}$. For the even rows in the displayed coordinates,
$$
 S=\sum_{r\in R,\,2\mid r}r=m\mu+(m-1)D/2.
$$
The sums of the even and odd labels exceed $S$ by $e$ and $o$, respectively, by counting the two parities of $T$. On each of the two column parity grids against these even rows, the [second-moment identity (1)](bichromatic-balanced-colours.md) gives $(V-S)^2\equiv S^2\pmod m$, where $V$ is its colour's label sum. Thus $m\mid A^2-a^2$ and $m\mid D^2-4a^2$. Subtracting the latter expression from twice the former yields
$$
 m\mid(A-a)^2.
$$
Finally $a\ge m$ because the $m-1$ distinct positive inner radii are less than $a$. Therefore $A-a\le m$. Equality would force $A=2m$, $a=m$, whereas the common row span $w=A+A'$ is at most $2a$ and $A'>0$. Thus $0<A-a<m$, impossible when $m$ is squarefree. This proves the theorem for squarefree $m$.

## Prime divisors of the two radii

Since $m\nmid C$ but $m\mid C^2$, choose a prime $p$ with $v_p(C)<v_p(m)$. Then $p\mid C$ and $p^2\mid m$. Also $m\mid A^2-a^2=CD$, so $p\mid D$. The odd prime $p$ therefore divides $A,a$. Put $q=m/p$. For residues $j$ modulo $p$ let $T_j$ be the members of $T$ in that residue, and put $k_j=|T_j|+[j=0]$. Their sum is $m$. From the explicit lists above, the numbers of row and label coordinates in residue $j$ both equal $2k_j$. The column count is $k_j+k_{-j}+2[j=0]$.

The grid on columns of residue zero and rows of residue $j$ uses only the two label families of residue $j$. For $k_j>0$, the grid bound gives $k_0+1+k_j\le2k_j+1$, so $k_0\le k_j$. Let $I$ consist of the residues with $k_j>0$. It cannot consist of zero alone: then the $m-1$ distinct absolute values of $T$ would all be positive multiples of $p$ less than $a<2m$.

Suppose $I$ is proper and contains a nonzero residue. Choose a nonzero $i$ with $k_i=J=\max_j k_j$, possible since $k_0$ is a minimum on $I$. If $k_0\ge2$, each $j\in I$ has at least two column coordinates. The grid on those columns and the $2J$ rows of residue $i$ must use both diagonal families: a single slope would need at least $2J+2-1$ labels, by the elementary sumset bound on the real line. Thus $i+j,i-j\in I$ for every $j\in I$. In particular $i+I=I$, which forces $I$ to be the entire group. Hence a proper $I$ has $k_0=1$. On the grid of column residue $i$ and row residue $i$, the perimeter bound now gives
$$
 J+k_{-i}+2J-2\le2k_0+2k_{2i}\le2+2J.
$$
Thus $J\le4$, whereas $J\ge m/|I|>m/p\ge p$. This is impossible for $p\ge5$; for $p=3$ it also fails since $m\ge17$.

Consequently $I$ is the full group. For any nonzero $j$, if $k_j+k_{-j}\ge2q+1$, the perimeter bound on columns of residue $j$ and rows of residue $i$ gives, by integrality,
$$
 k_{i-j}+k_{i+j}\ge k_i+q
$$
for all $i$. Summation forces equality everywhere. With $u_i=k_i-q$, the recurrence $u_{i+j}=u_i-u_{i-j}$ gives $u_{i+3j}=-u_i$ and $u_{i+6j}=u_i$. If $p=3$ all $u_i$ vanish by the first identity; otherwise periodicity modulo $p$ makes them constant by the second, and the recurrence makes that constant zero. This contradicts $k_j+k_{-j}\ge2q+1$. Therefore $k_j+k_{-j}\le2q$ for all nonzero $j$. Summing over these residues gives $k_0\ge q$. As $k_0$ is a minimum, this proves $k_j=q$ for every residue.

For $j\ne0$, restrict to columns of residue zero and rows of residue $j$. This is a full wide grid of size $(2q+2)\times2q$, covered by $2q$ labels of residue $j$ in each family. Its column set is symmetric and has extrema $\pm A$. Its rows are $T_j+\{a,A\}$ and its labels are $T_j+\{0,D\}$. Thus it has the paired form used in the case $W<D$, with row separation $C$, label separation $D$, and pair centres $T_j+D/2$. Its row span is $\operatorname{span}(T_j)+C<D$ since every member of $T$ has absolute value less than $a$. The same upper- and lower-side argument gives central symmetry of both the rows and the labels about the subframe midpoint. The positive-label descent for a symmetric, lossless wide frame now proves that the $2q$ labels form an arithmetic progression. This part of the [wide-frame proof](bichromatic-wide-frames.md) uses only the full rectangle and its labels. The lower half of this progression is $T_j$ and the upper half is $T_j+D$, since $\operatorname{span}(T_j)<D$. Its step $d$ is divisible by $p$ and $D=qd$, so $m\mid D$. As $2m<D<4m$, this gives $D=3m$ and $d=3p$.

The span of $T_j$ is now $D-3p$. As $T_j\subseteq[1-a,a-1]$, we have $D-3p\le2a-2=D-C-2$. Thus $C\le3p-2$; since $C$ is an odd positive multiple of the odd prime $p$, $C=p$. The relations $C<m$ and $m\mid C^2$ give $m=p^2$. In particular $p\ge5$ as $m\ge17$.

We finish by comparing the residue progressions. For $j=1,\ldots,p-1$ let $h_j$ be the midpoint of the $p$-term progression $T_j$. It belongs to $T_j$, so $h_j\equiv j\pmod p$. Using $a=(3p^2-p)/2$ and the half-span $3p(p-1)/2$, the interval $[1-a,a-1]$ gives $|h_j|\le p-1$. Hence $h_j=j+p\epsilon_j$ with $\epsilon_j\in\{0,-1\}$. All labels of residue $j$ are congruent to $h_j$ modulo $3p$. The rows of this residue occupy the two distinct residues $h_j+p,h_j-p$ modulo $3p$, since $\{a,A\}\equiv\{p,-p\}\pmod{3p}$.

Take a column $x\in T_1$ and rows of residue $j$ for $2\le j\le p-2$. The two row residues must be covered by the two available label residues. As each family gives only one choice modulo $3p$, we have
$$
 \{h_{j-1}+h_1,h_{j+1}-h_1\}=\{h_j+p,h_j-p\}\pmod{3p}.
$$
Adding the two elements gives $\epsilon_{j-1}+\epsilon_{j+1}-2\epsilon_j\equiv0\pmod3$. This second difference lies between $-2$ and $2$, so it is zero. All $\epsilon_j$ are constant, since they form an arithmetic progression in $\{0,-1\}$ of length $p-1\ge4$. Reflection of the rows about the frame midpoint replaces $T_j$ by $-T_{p-j}$ in all three defining lists (the label set becomes $D-L$). It interchanges the two constant choices, so take $h_j=j$. At $j=2$ the first member on the left is then $h_2$, which is neither of the required residues. This rules out the final possibility and proves the theorem.
