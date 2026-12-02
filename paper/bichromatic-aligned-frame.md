# The last aligned parity frame

Let $n=4m$, $m=2h$, and suppose $m\ge8$ is divisible by four. Use the [four-grid normalization](bichromatic-eight-means.md), in which the two empty parity sums on each axis are $1,-1$ and $t,-t$ and the two colours have coordinate sums $(u,-tu),(v,tv)$. We exclude $t=u=1$, $v^2\ne1$.

## The two empty axes and the physical labels

The [anti-transposition argument](bichromatic-aligned-anti-reflection.md) reflects the empty row sets onto the opposite empty column sets. The matched colour has both matched parity sets symmetric about its own queen means. Denote those physical column and row means by $c,r$, respectively, using board indices $0,\ldots,M$ with $M=4m-1$. Both are integers because each matched set is symmetric and all its coordinates have the same board parity. Use $c,r$ as the new origins. The empty columns are now $K\cup F$ and the empty rows $K\cup(-F)$, where $K=-K$, each set has $m$ members, and $F$ has nonzero mean $f$. On the column axis $K$ and $F$ have opposite coordinate parities. The matched colour has a common symmetric multiset $L$ of $m$ differences and $m$ sums in these origins, covering $K\times(-F)$ and $F\times K$.

The other colour covers $K\times K$ and $F\times(-F)$. Its mean physical difference equals the difference between the **full empty** row and column means, since $t=1$ gives its normalized difference sum zero. The full empty means are $r-f/2,c+f/2$. Consequently this colour's difference total in the new origins is $-mf$. There is also a constraint coming from the board. Its physical queen means on the column and row axes are $2M-3c-f,\ 2M-3r+f$. Indeed the whole column axis has sum $2mM$, and the empty columns and the matched queens together have sum $m(3c+f)$. The row calculation is the same with $f$ negated. Equating the two expressions for the other colour's mean physical difference yields

$$ 4(r-c)=3f. \tag{1} $$

On $K\times K$ keep only labels paired with their negatives in both slopes, counting distinct values. This preserves coverage, since all four combinations of signs on the two diagonal labels occur among the symmetries of this square. The retained differences have size at most $m-1$ since the true difference total is nonzero. Thus sum zero is necessary, or all $m$ points $(x,-x)$ would need distinct differences. The paired sum set has odd cardinality, hence size at most $m-1$. The perimeter needs at least $2m-2$ labels. Both sets therefore have size $m-1$, and the [sharp square lemma](bichromatic-sharp-squares.md) identifies them as a single symmetric set $N$ containing zero. Each physical multiset has one further occurrence, possibly repeated. The extra difference is $-mf$, and we denote the extra sum by $s$.

On $F\times(-F)$ the map $(x,y)\mapsto(-y,-x)$ fixes differences and negates sums. This permits deletion of the extra sum occurrence, whether it lies in $N$ or outside it. Reflect the row coordinate. We obtain coverage of $F\times F$ by differences $N$ and sums $N\mathbin{\dot\cup}\{mf\}$.

## The two possible sizes of the symmetric hull

Put $Z=F\cup(-F)$. The matched colour covers $K\times Z$ with $L$ in both slopes. The perimeter bound gives $|Z|\le m+2$, and $f\ne0$ gives $|Z|>m$. Write $E=F\setminus(-F)$, so $\sum E=mf$. If a cell of $F^2$ misses both labels in $N$, its coordinate sum must equal $mf$. Neither nonzero coordinate can have its opposite in $F$, since negating it preserves the absence of both labels in $N$ while changing the coordinate sum. A cell with equal absolute coordinates has zero as a label. These facts restrict the possible holes in the coverage of $Z^2$ by $N$ alone.

**One additional coordinate.** Here $Z$ contains zero, and $E=\{mf\}$. The only possible holes in $Z^2$ are $(0,\pm mf)$ and their transposes. The perimeter contains $4m$ cells, while $N$ in both slopes covers at most $4m-4$ of them. Thus all four holes lie on the perimeter, and $A=|mf|$ is the largest radius. At coordinate zero the remaining targets give $N=F\cap(-F)$. Let $B=\max N$, with $0<B<A$. For every positive $z\in N$, the cells with absolute coordinates $(A,z)$ and $(B,z)$ imply $A-z,B-z\in N$, since the larger sum is above $B$. Therefore $A-B$ is a member. Composing the two reflections gives $z-(A-B)\in N$ for $z\ge A-B$, while $0<z<A-B$ is impossible because $A-z>B$. All positive members descend to zero and the chain from the maximum fills every step. It follows that $N$ is a progression of step $A-B$, with $B=(m/2-1)(A-B)$, so $A-B=2|f|$. The actual set $F=N\cup\{mf\}$ is a progression of length $m$ with this step. Its coordinates all have the parity of zero, so the step is even and $f$ integral. Equation (1) makes $f$ a nonzero multiple of four. The resulting span $2|f|(m-1)$ exceeds the board width $4m-1$.

**Two additional coordinates.** Now $0\notin Z$ and $E=\{p,q\}$ with distinct absolute values. The only possible holes in $Z^2$ are the eight sign choices and transposes of $(p,q)$. There are $4m+4$ perimeter cells and again at most $4m-4$ hits. All eight holes occur on the perimeter, all other boundary cells are covered exactly once, and one of $|p|,|q|$ is its extreme radius $A$. Reverse both axes if necessary and take $p=A$.

Write $B=\max K$. The [symmetric wide-rectangle descent](bichromatic-wide-frames.md) on $Z\times K$ gives $\delta=A-B>0$, and

$$
\begin{aligned}
 L&=\{\pm(2i-1)\delta:1\le i\le h\},\\
 K&=\{\pm(A-(2i-1)\delta):1\le i\le h\},\\
 Z&=\{\pm(A-2i\delta):0\le i\le h\}.
\end{aligned}
$$

Indeed saturation requires every line to hit one extreme side at radius $A$ and an open side at radius $B$. A repeated zero would lose boundary hits; hence $L$ is distinct and zero-free. The positive labels descend from the maximum to $\delta$ by steps $2\delta$. The two side projections give the axes displayed above. Since $A,B$ have opposite parities, $\delta$ is an odd integer.

Put $a=A/\delta$ and henceforth use units of $\delta$. The largest positive matched-colour label $2h-1$ is strictly smaller than $a+(a-1)$, since the tangent hits just one boundary cell, so $a>h$. Also $a\notin\{h+1,\ldots,2h\}$. Indeed for any such integer choose $1\le i,i'\le h$ with $i+i'=a$; then the interior coordinates $a-2i,a-2i'$ are opposite, or zero if the indices coincide, contrary to their distinct absolute projections.

Let $1\le j\le h$ be the index for $|q|=|a-2j|$. Write $U_i=2i$, $V_i=2a-2i$. In these units the perimeter of $Z^2$ at outer coordinate $a$ requires one positive label of $N$ from each pair $\{U_i,V_i\}$ for $1\le i\le h$, $i\ne j$. The perimeter of $K^2$ at $a-1$ requires one from each pair $\{U_i,V_{i+1}\}$ for $1\le i<h$. Each list selects $h-1$ labels, the full number of positive members of $N$. The $U$'s and $V$'s are disjoint, since $U_i=V_{i'}$ would give the forbidden integer $a=i+i'$. In the first list $V_1$ cannot be used and in the second list $U_h$ cannot be used. Propagating from either end until the omitted index yields

$$ N_{>0}=\{2i:1\le i<j\}\ \cup\ \{2a-2i:j<i\le h\}. \tag{2} $$

## The exceptional index is an endpoint

In the same units $q=2j-a$ or $a-2j$, $F=Z\setminus\{-a,-q\}$, and the extra sum on $F^2$ is $a+q$. Apply the product interpolation functional on $F^2$ to $y^2P(x,y)$, where $P$ is the diagonal polynomial with differences $N$ and sums $N\mathbin{\dot\cup}\{a+q\}$. Its total degree after multiplication is $2m+1$, three beyond the interpolation degree $2m-2$. After division by $(-1)^h\binom{2h}{h}$, the resulting expression is

$$
\frac{4(j-h)(2h+1-2a)(h+j-a)}{2h-1}
\begin{cases}-j,&q=2j-a,\\ j-a,&q=a-2j.\end{cases}
\tag{3}
$$

For an explicit check, for $k=1,2,3$ take the axis power sums from $\sum_{z\in Z}z^k-(-a)^k-(-q)^k$, and the difference power sums from (2) and its negatives. The sum power sums are the difference power sums plus $(a+q)^k$. In the standard leading-coefficient formula a term with complete homogeneous indices $i,j'$ on the axes and root-polynomial depths $d,s$ on the labels takes the coefficient of $z^{m-1+i}$ in $(1-z)^{m-1-d}(1+z)^{m-s}$, with $i+j'+d+s=3$. This gives (3) in both cases. [Symbolic verification](../code/frame/check_aligned_frame_hole.py)

The expression must vanish. We have $a>h\ge j>0$. The factor $2h+1-2a$ cannot vanish because $A$ is integral and $\delta$ odd. The factor $h+j-a$ cannot vanish by the prohibition on integer $a$ in this interval. Thus $j=h$.

## Distinct occupied columns

Return to board units. All members of $N$ are now even multiples of $\delta$ through $(m-2)\delta$ in magnitude, and $L$ consists of the intervening odd multiples through $(m-1)\delta$. Across the two slopes, at most two queens use either exceptional occurrence. Each remaining queen has its two diagonal labels divisible by $\delta$, so its raw column is congruent to $c$ modulo the odd integer $\delta$. The $2m-2$ distinct columns required cannot fit in one residue modulo any $\delta\ge3$ on $4m$ columns, for $m\ge8$. Hence $\delta=1$.

Those same queens have column offset of magnitude at most $m-1$. There are $2m-1$ integer offsets in that interval, so at most one can belong to the empty columns. But $K$ contains both $\pm(A-(m-1))$, distinct since $A$ is now an integer greater than $2h=m$ by the projection constraint. Thus $A>2m-2$. The largest radius of $K$ is $A-1$ about the integral centre $c$, giving $A\le2m$ from the width of the board. Therefore $A=2m-1$ or $2m$. At $j=h$, $mf=A+q$ is $m$ or $2A-m$. Consequently

$$ f\in\{1,\ 3-2/m,\ 3\}. $$

For $m\ge8$ none has integral $3f/4$, contradicting (1). This completes the aligned-frame exclusion.
