# Reflection in a wide rectangle of empty lines

**Lemma.** Let $g\ge2$ be even. Suppose $X,Y$ have $g+2,g$ distinct real coordinates, respectively, and that $g$ difference labels $D$ and $g$ sum labels $S$ cover $X\times Y$ diagonally. Write $t$ for the mean of $X$. Then
$$X=2t-X,\qquad S=D+2t.$$
The conclusion allows arbitrary spacing on either axis. The difference convention is $y-x$.

**Proof.** Translate the column axis by $t$. The translated $X$ has mean zero, and we must prove $X=-X$ and $D=S$ in these coordinates. Put $P(x,y)=\prod_{d\in D}(y-x-d)\prod_{s\in S}(y+x-s)$. Reflection in the column axis gives the second covering $(-X,Y,S,D)$.

Write $p_r(Z)=\sum_{z\in Z}z^r$ and let $L_Z$ extract the leading coefficient of the remainder modulo $\prod_{z\in Z}(T-z)$. On $T^{|Z|-1+i}$ its value is the coefficient of $w^i$ in $\prod_{z\in Z}(1-zw)^{-1}$, interpreted as zero for $i<0$. For $1\le r\le g$ compare $L_X L_Y(x^a y^{r-a}P)$ for the two coverings, for $0\le a\le r$. Both values vanish. By induction assume the moments of the two inputs agree in every degree less than $r$. Put
$$j=g+1-a,\quad N=2g-r,\quad c_j=[z^j](1-z^2)^g,\quad f_j=[z^j](1-z)^{g-r}(1+z)^g.$$
For every **odd** $j$ in the interval $[g+1-r,g+1]$, the difference of these equations, multiplied by $r/2$, is
$$
 {\bf1}_{r\text{ odd}}\,c_{j+r}p_r(X)- f_j\big(p_r(D)-p_r(S)\big)=0. \tag{1}
$$
Indeed each term before subtraction has total weight $r$, with each power sum $p_i$ assigned weight $i$. Terms involving only lower moments cancel. The coefficient of $p_r$ in a complete homogeneous symmetric function of degree $r$ is $1/r$, and its coefficient in $[w^r]\prod(1-zw)$ is $-1/r$. The two label contributions have coefficients $f_j$ and $(-1)^j f_j$, respectively. These statements follow by expanding the logarithms of the generating polynomials.

At $r=1$ the column moment is already zero and $f_{g+1}\ne0$ by expansion. For even $r$, the interval contains the two odd indices $g-1,g+1$. They cannot both have $f_j=0$. Indeed logarithmic differentiation gives the recurrence
$$r f_j=(j+1)f_{j+1}+(N-j+1)f_{j-1}.$$
Two zeros two indices apart would force their intervening coefficient and then $f_0$ to vanish. This also applies at $r=g$, where $g+1$ is just outside the support and $f_{g-1}=g$. Thus (1) gives equality of the label moments.

For odd $r\ge3$ the vectors $f_j$ and $v_j=c_{j+r}$ on these odd indices are linearly independent. For $r=3$, write $g=2h$. The ratios of the coefficients at $g+1$ and $g-1$ are
$$
 {f_{g+1}\over f_{g-1}}=-{h-3\over h},\qquad
 {v_{g+1}\over v_{g-1}}=-{h-1\over h+2},
$$
which differ. The first ratio follows by expanding $(1+z)^3(1-z^2)^{g-3}$. For $r\ge5$ choose an interior odd index $j$. If the vectors were proportional, the proportionality factor would be nonzero by the recurrence. Iterating the recurrence twice and substituting
$$v_{j+2}/v_j=-(N-j)/(j+r+2),\qquad v_{j-2}/v_j=-(j+r)/(N-j+2)$$
would give
$$r^2=r\left({(j+1)(N-j)\over j+r+2}-(N-j+1)\right)<0.$$
This is the same coefficient calculation used for the [square grid](bichromatic-sharp-squares.md). Thus (1) forces both the odd moment of $X$ to vanish and the two label moments to agree.

Newton's identities now give $D=S$. For the last needed odd moment $r=g+1$, repeat the comparison at $j=g-1$ ($a=2$). The label polynomials are identical and all lower moments agree. The only remaining term is $c_{2g}p_{g+1}(X)$ with $c_{2g}\ne0$. Hence every odd moment of $X$ through $g+1$ vanishes. Its monic polynomial of degree $g+2$ is even, so $X=-X$. $\square$

## Consequences for half-size covers

Let $n=2k$, $k$ even, with board coordinates $0,\ldots,2k-1$. If a dominating $k$-set has $k+2$ empty columns, it has exactly $k$ empty rows by the [grid bound](bichromatic-half-bound-mod16.md). Apply the lemma to the entire empty grid. Its column set is symmetric about $t$, and the queen sum labels are the difference labels translated by $2t$. In particular the mean queen column coordinate is $t$.

Write $w_1,w_2$ for the two excess occupied column occurrences (equal if a column contains three queens). Since $2t$ is integral by reflection of the column extrema, summing columns with their multiplicities gives
$$
 w_1+w_2=2k-1+(k+1)j,\qquad j=2t-(2k-1)\in\{-1,0,1\}.
$$
The three choices follow from $0\le w_1+w_2\le4k-2$. If the two empty column parity classes both have odd size, $t$ cannot be an integer. Reflection about an integer would preserve both odd classes and each would have to contain $t$. Thus $j=0$, the empty columns are symmetric about the board midpoint, and the two excess occurrences are also a reflected pair. If the parity classes have different sizes, reflection preserves parity, $t$ is an integer, and $t=k-1$ or $k$.

There is a second application specific to balanced covers on $Q_{4m}$ for even $m$. Suppose an empty column parity class $C_H$ has $m+2$ members. Each empty row parity class has exactly $m$ members, by the grid bound applied to $C_H$ with each row class and the fact that there are at least $2m$ empty rows. The [equal-count theorem](bichromatic-unequal-colours.md) gives $m$ queens of each colour. Applying the lemma to both grids yields the same reflection $C_H=2t-C_H$ and $S=D+2t$ for the queen labels *within each colour*. The centre $t$ is an integer as the extreme columns have the same parity. If $C$ is the full empty column set, the full diagonal label families now cover $(C\cup(2t-C))\times R$. Its row set has $2m$ members, so the grid bound gives
$$|C\cup(2t-C)|\le 2m+2.$$
Thus at most two reflected columns need to be adjoined even when all occupied columns are distinct.

## The remaining diagonal labels at orders $12$ modulo $16$

Let $n=4m$, $m\equiv3\pmod4$, $m\ge7$. The [reflected-row theorem](bichromatic-sharp-squares.md) gives $C_H=t+K$ with $K=-K$, and the full empty row set is symmetric about the board midpoint $b=(n-1)/2$. Put the origin at $(t,b)$. All $k=2m$ occupied labels in each diagonal family are distinct by the [balanced-colour reduction](bichromatic-balanced-colours.md). In these coordinates the full two families are the same set $L$, and $L=-L$. In particular reflection of the rows about the board midpoint interchanges the diagonal patterns of the two colours exactly.

To see this, work first with one colour. Its $m$ difference and sum labels cover $K\times Y$ with $|Y|=m$. Let $F,G$ be their monic root polynomials. Since $K=-K$, the antisymmetrization $F(y-x)G(y+x)-G(y-x)F(y+x)$ vanishes there. If the first unequal coefficient occurs in degree $m-r$, its top homogeneous part is proportional to
$$(y^2-x^2)^{m-r}\big((y+x)^r-(y-x)^r\big).$$
A polynomial of degree $N$ vanishing on a product grid must have zero coefficient at $x^jy^{N-j}$ whenever the grid contains at least $j+1$ columns and $N-j+1$ rows, by interpolation on subsets of those sizes. Thus the odd coefficients of $(1-z)^{m-r}(1+z)^m$ with $m+1-r\le j\le m$ would vanish. For $r=1,2$ the coefficient at $m$ is nonzero by expansion, since $m$ is odd. For $r\ge3$ the interval includes $m-2$ and $m$, which cannot both vanish by the recurrence in the lemma. Therefore $F=G$ for each colour.

Now let $H$ be the common full root polynomial of degree $k$. Its coefficient of degree $k-1$ is zero. Indeed the mean row coordinate of all the queens is the board midpoint, and the equality of the two label families makes their mean that same row coordinate in the translated frame. Suppose the first odd power of $z$ with a nonzero coefficient in descending order in $H(z)$ is $z^{k-r}$, so $r\ge3$ is odd. Subtract $H(-y+x)H(-y-x)$ from $H(y-x)H(y+x)$. The result vanishes on the full empty-column and empty-row grid because its row set is symmetric. Its top homogeneous part is proportional to
$$(y^2-x^2)^{k-r}\big((y+x)^r+(y-x)^r\big).$$
The grid has at least $k$ rows and $k$ columns. For even $j$ with $k+1-r\le j\le k-1$ the coefficient of $z^j$ in $(1-z)^{k-r}(1+z)^k$ must vanish. For $r=3$, $j=k-2$ gives $-2(-1)^{k/2-1}\binom{k-3}{k/2-1}$, which is nonzero. For $r\ge5$ the range contains two consecutive even indices and the recurrence again gives a contradiction. Hence $H$ is even. The half-integer row origin makes row reflection interchange the two board colours.

## Excluding the entire progression

**Theorem.** Every half-size dominating set on a board of order $n\equiv12\pmod{16}$ is monochromatic. Consequently $\gamma(Q_n)=n/2$ on this progression exactly at $n=12$.

**Proof.** At order 12 the monochromaticity of every half-size cover follows from the small-order result recalled immediately before [Weakley’s Conjecture 4](https://doi.org/10.37236/10617). Assume now $n=4m$, $m\equiv3\pmod4$, $m\ge7$, and retain the centred coordinates $(t,b)$ and $k=2m$ above. Write $C,R$ for the full empty column and row sets. The high empty column set consists of $m+1$ even coordinates and is invariant under negation. The low set consists of $m-1+e$ odd coordinates, where $0\le e\le2$. The full row set is symmetric and has size $k$.

As the two diagonal families coincide, they also cover $X\times R$, where $X=C\cup(-C)$. The grid bound gives $|X|\le k+2$. The enlarged low class is symmetric and has even size since it has no zero. Its size is therefore $m-1$ or $m+1$. In the first case $e=0$ and $C=X$ has sum zero. All occupied columns occur once and their sum in centred coordinates is zero as well, since $D=S$. The sum of all board columns would be zero, forcing $t=b$, whereas $t$ is integral and $b$ is a half-integer. Thus $|X|=k+2$.

Put $A=\max X$ and $B=\max R$. We have $A>B$. Otherwise the two rows at $\pm B$ would need $2(k+2)$ diagonal incidences, with at most two diagonals meeting both rows, exceeding the capacity $2k+2$. The $4k$ boundary targets now exhaust the $2k$ diagonals, and every target is covered once. Every diagonal hits one of the two extreme columns and one open horizontal side. Indeed no line can hit both extreme columns, and the $2k$ targets on those columns already exhaust all lines. This argument applies to the enlarged grid even when some of its columns are outside the original board.

Write $P$ for the positive members of $L=D=S=-L$. All labels are half-integers, so $|P|=m$. With $\delta=A-B>0$, every label has absolute value at least $\delta$ from its vertical-side hit. At the upper right corner the tangent diagonal has only one boundary target, so the other diagonal must cover it. Hence $\delta\in P$. Every $p\in P$ satisfies $p<A+B$ since equality would again be tangent. The coordinates where the lines of labels $\pm p$ meet the sides yield
$$X=\{\pm A\}\ \cup\ \{\pm(p-B):p\in P\},\qquad R=\{\pm(p-A):p\in P\}.$$
For example $y+x=p$ hits the right side at $y=p-A$ and its open horizontal side at $x=p-B$; reflecting the lines gives the remaining signs. Each displayed collection attains its full cardinality.

Now for every $p\in P$ the point $(\delta-B,p-A)$ belongs to the grid. Its absolute diagonal labels are $|p-2\delta|$ and $|p-2B|$. The latter cannot be in $P$. If $p\ge2B$, it is less than $\delta$ by $p<A+B$. If $p<2B$, membership of $2B-p$ would repeat an interior column in the formula for $X$, including the case $p=B$ which would repeat zero. Thus $|p-2\delta|\in P$. For $p>\delta$ this forces $p\ge3\delta$ and $p-2\delta\in P$. Descending from the largest member gives $P=\{\delta,3\delta,\ldots,(2m-1)\delta\}$.

Put $d=2\delta$, a positive odd integer since $A$ is integral and $B$ is a half-integer. For a queen at $(u,v)$ in these centred coordinates, both $v-u$ and $v+u$ are odd multiples of $d/2$, so $2v$ is a multiple of $d$. All occupied board rows therefore lie in a single residue class modulo $d$ (as $d$ is odd). There are $k$ distinct occupied rows on a board of order $2k$. If $d\ge3$, such a class has at most $\lceil2k/3\rceil<k$ rows. Hence $d=1$.

The common label set $L$ now consists of the $k$ consecutive half-integers from $-m+1/2$ to $m-1/2$. Each queen row $v$ is the mean of its two labels, hence lies in this interval. The $k$ distinct queen rows must use all of $L$. As each diagonal family also uses all of $L$ exactly once, summing $(v-u)^2+(v+u)^2=2v^2+2u^2$ gives $\sum u^2=0$. All queens would lie in the same column, contrary to the established empty-column counts. This proves the theorem, with its numerical characterization following from the [monochromatic classification](queen-domination-half-bound.tex#L98). $\square$

Weakley’s independent upper bounds give the following exact consequences beyond order 74:
$$
\gamma(Q_{76})=i(Q_{76})=39,\qquad \gamma(Q_{92})=i(Q_{92})=47,\qquad \gamma(Q_{108})=i(Q_{108})=55.
$$
In each case the theorem excludes a half-size cover, and an independent cover uses one more queen. [Weakley, Proposition 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf/#page=17)

## A reduction for multiples of eight

Let $m$ be even and suppose a mixed half-size cover of $Q_{4m}$ has an empty column parity class of size $m+2$. Use the notation of the second application above, so the column centre $t$ is integral, $k=2m$, $X=C\cup(2t-C)$ in board coordinates, and the two full diagonal families coincide after subtracting $t$ from the column coordinates. Then $|X|=k+2$. Its parity classes have sizes $m+2$ and $m$.

In fact $|X|=k$ would give $C=X$ and $k$ singly occupied columns. The empty and occupied columns would both have mean $t$, contrary to the board's half-integer midpoint. Suppose instead $|X|=k+1$. In centred columns write $X-t=\{0\}\cup(\pm U)$ with $m$ positive radii. Coverage at zero gives equality of the common label set and the empty row set $R$, retaining the board's row coordinates. The [endpoint argument](bichromatic-odd-quarter-frames.md) applies without a parity assumption on $m$ up to the following conclusions: the board endpoints $0,2k-1$ belong to $R$, there is a unique large radius $u>(2k-1)/2$, $R=H\cup(u+H)$ with $|H|=m$ and $H=(2k-1-u)-H$, and $u=k$. Here the last equality follows because the alternative of one repeated column is excluded by the congruence $(2k+1)t=k(2k-1)+w$ for its board index $w$. In the remaining case the missing hull element has absolute value $k$. The endpoint description $R=\{0,2k-1\}\cup U\cup(2k-1-U)$ now gives $U=(H\setminus\{0\})\cup\{k\}$. As $H=k-1-H$ and $k$ is even, $H$ has the same number of indices of each parity. Replacing zero by $k$ preserves this equality. Thus the two column classes in $\{0\}\cup(\pm U)$ have sizes $m+1,m$, contradicting the class of size $m+2$. The earlier upper bound $|X|\le k+2$ finishes the reduction.

For either row parity consider its lossless diagonal grid with the larger column class. A general span restriction holds on such a grid of size $(g+2)\times g$, for even $g\ge2$. Let $A>a$ be the two largest positive column radii after centring, let $W$ be the row span and $L$ the common label set from the reflection lemma. Then $W\le A+a$, and if $W<A+a$, the row and label sets are both symmetric about the midpoint of the row extrema.

To see this, translate the smallest row to zero. The wide grid has $2A>W$ and all its diagonal lines have two boundary hits. The row at zero forces label $A$ since $-A$ would be tangent, and the second hit of the line $y+x=A$ is on the open upper side at $x=A-W$. Hence $|A-W|\le a$. Each label is uniquely matched to a row $y$ by $y+A$ or $y-A$. If $W<A+a$, serving an opposite-column pair at radius $a$ with that label requires a row at distance $A-a$ from $y$, with the direction fixed by the label's sign choice. All $g$ such pairs need coverage, giving a permutation of the row set along edges of length $A-a$. The graph of these edges is a union of paths, so each cycle is a transposition. Writing $H$ for the pair midpoints, the rows are $H\pm(A-a)/2$ and the labels are $H\pm(A+a)/2$. The upper and lower open-side hits must give the same absolute interior column radii. As in the [two-radius argument](bichromatic-odd-quarter-frames.md), these are the multisets $|H-c+e|$ and $|H-c-e|$ for row midpoint $c$ and $e=(A+a-W)/2>0$. Equating even moments gives central symmetry of $H$, hence of the rows and labels. The case $W=A+a$ remains possible for this local argument.
