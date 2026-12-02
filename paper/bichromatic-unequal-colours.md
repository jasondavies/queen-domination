# Equal colour counts on boards of order divisible by four

**Theorem.** If a dominating set of $2m$ queens on $Q_{4m}$ uses both square colours, then it contains exactly $m$ queens of each colour.

Weakley’s Proposition 11 also permits a split of $m-1$ and $m+1$. Neuhaus’s Lemma 4.4 states equal counts for $4\mid n$ and $n\ge14$. In the last step of its proof on p. 65, integrality of $n/8-1/2$ gives $n\equiv4\pmod8$, which is compatible with $4\mid n$. The argument below excludes this remaining case. Together with Weakley’s result for odd $n/2$, it forces the two colour counts in every bichromatic half-size cover of an even board to be $\lfloor n/4\rfloor$ and $\lceil n/4\rceil$. [Weakley, Proposition 11](https://doi.org/10.37236/10617) · [Neuhaus, Lemma 4.4, pp. 64–65](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=77)

Suppose to the contrary that the two colours occur in unequal positive numbers. Put $k=n/2$. The [parity-grid proposition](bichromatic-half-bound-mod16.md) gives $m=2h+1$ with $h$ positive and even. There are $2h$ minority queens and $G=2h+2$ majority queens, with $n=8h+4$. All occupied rows and columns are distinct. On each axis there are $G$ empty indices in one parity class (called high) and $2h$ in the other (low). The minority queens are on the two cross parity classes, with $h$ in each. We exclude the resulting two minority grids by determining their allowed diagonal labels.

## The two minority rectangles

Write $X_H,X_L,Y_H,Y_L$ for the four sets of empty indices. Choose the largest odd distance $d$ between two empty indices, over both axes. Two empty columns at this distance contain one minority-colour target in each of the $k$ empty rows, since the columns have opposite parity. The $4h=k-2$ minority diagonal occurrences must cover all $k$ targets. A line can hit two of them only if their rows are distance $d$ apart, and each such pair offers only one common diagonal for its two minority-colour targets. At least two row pairs must therefore be at distance $d$. Starting with rows gives the transposed assertion. Consequently both axes attain $d$, and both attain it with at least two pairs.

In each axis these pairs can only run from the smallest high index to the largest low index or vice versa. Both distances equal $d$. Thus the midpoints of the high and low intervals on that axis coincide. Each midpoint is integral since both endpoints of either interval have the same parity. Take these midpoints as the coordinate origins. Denote the radii of $X_H,Y_L,X_L,Y_H$ by $A,B,C,D$, respectively. In particular $A+C=B+D=d$.

Consider $X_H\times Y_L$. Its boundary contains $2G+4h-4=8h$ targets. Each of the $4h$ minority diagonal occurrences covers at most two, so all cover two and each target is hit once. If $A<B$, the two horizontal sides need $2G>4h$ labels. If $A=B$, only the two corner-to-corner diagonals can meet both horizontal sides, giving at most $4h+2<2G$ hits there. Therefore $A>B$. Transposing yields $D>C$. Put $\delta=A-B=D-C>0$.

Every minority diagonal hits exactly one vertical side of the wide rectangle and exactly one horizontal side of the tall rectangle. All labels within each family are distinct, and their absolute values are at least $\delta$. The upper right corner of the wide rectangle needs a label of absolute value $\delta$, since its other diagonal is tangent and has no second boundary target.

In fact the occupied minority sum and difference labels are the same set, invariant under negation. To see this, write a line as $y+\sigma x=l$, with $\sigma=\pm1$. At its horizontal-side hit on the tall rectangle its column is

$$x=\sigma\,\operatorname{sgn}(l)(|l|-D).$$

At its second boundary hit on the wide rectangle, on a horizontal side away from the extreme columns, its column is $x'=\sigma\,\operatorname{sgn}(l)(|l|-B)$. Join these two columns by one edge for each occupied line. The vertex sets are $X_L$ and $X_H\setminus\{\pm A\}$. Every vertex has degree two, from its two horizontal-side targets. The underlying simple graph is a subgraph of disjoint paths on the integer line: the parity classes are disjoint, and all edge lengths are $|D-B|>0$. At a leaf the unique edge must be doubled, saturating its neighbour. It follows that every component consists of one doubled edge.

The two labels at a vertex of $X_L$ have opposite signs, since their tall-rectangle hits are on opposite sides. They have equal $\sigma\operatorname{sgn}(l)$ since both go to the same $x'$, hence equal absolute value and opposite slopes. Thus the sum-label set is the negative of the difference-label set. Transposition preserves sum labels and negates difference labels, and exchanges the two rectangles, giving equality of the two label sets as well.

Write their common set as $\pm K$ for a set $K$ of $h$ positive integers of the parity of $\delta$, with $\min K=\delta$. The side-hit formulas and their transposes give

$$
\begin{aligned}
X_H&=\{\pm A\}\cup\{\pm(r-B):r\in K\},&
Y_L&=\{\pm(r-A):r\in K\},\\
Y_H&=\{\pm D\}\cup\{\pm(r-C):r\in K\},&
X_L&=\{\pm(r-D):r\in K\}.
\end{aligned}
$$

Each expression has the full stated cardinality, so none of its displayed coordinates coincide. In particular, every empty index set is symmetric, and the two minority coordinate sums are zero.

In fact the diagonal labels form an arithmetic progression,
$$K=\{\delta,3\delta,\ldots,(2h-1)\delta\}.$$
For any $r\in K$, the target $(\delta-B,r-A)$ lies in $X_H\times Y_L$. Its two absolute diagonal labels are $|r-2\delta|$ and $|r-2B|$. The second cannot belong to $K$. Indeed, $r<A+B=2B+\delta$, since a label of absolute value $A+B$ would be tangent to the wide rectangle and a larger one would miss it. If $r\ge2B$ the second absolute label is therefore smaller than $\delta$. If $r<2B$, membership of $2B-r$ would give a repeated coordinate among $\{\pm(u-B):u\in K\}$. Hence $|r-2\delta|\in K$. For $r>\delta$ this forces $r\ge3\delta$ and $r-2\delta\in K$. Descending from the largest element yields the stated progression.

Both labels of each minority queen are odd multiples of $\delta$, so its two coordinates are multiples of $\delta$. In particular $\delta$ is odd, since the minority occupies both column parities.

## Excluding equal high radii

We use a more general observation. On a board $Q_n$ with $4\mid n$ and $n>12$, a bichromatic half-size cover cannot have identical, centrally symmetric full empty-column and empty-row sets in coordinates centered at integer indices.

Indeed let the common index set be $X=-X$ and write $k=n/2$, which is even. We have $|X|\ge k$. Both main diagonal labels are necessary: without difference zero, the targets $(x,x)$ for all $x\in X$ require at least $k$ distinct sum labels, all from the same colour, of which there are fewer than $k$ queens. Similarly $(x,-x)$ forces sum zero.

For any target with difference and sum $(t,s)$, all four choices $(\pm t,\pm s)$ occur as labels of targets, by transposition and central reflection on $X\times X$. Their coverage requires both signs of $t$ in the difference family or both signs of $s$ in the sum family. Discard every nonzero label whose negative is absent from its family. Each family retains zero and complete pairs, hence at most $k-1$ labels. The grid has $4|X|-4$ boundary targets, forcing at least $2|X|-2$ retained labels in total. Thus $|X|=k$, all occupied rows and columns are distinct, and each family has exactly $k-1$ retained labels, summing to zero. There is exactly one further occurrence among its $k$ queen labels.

Let $U_x,U_y$ be the sums of the board's endpoints along each centered axis. They are odd, and the sums over all board coordinates are $kU_x,kU_y$. All empty indices sum to zero, so these are the queen coordinate sums as well. Thus the two extra label occurrences have values $k(U_y-U_x)$ and $k(U_y+U_x)$. The corresponding board diagonal label intervals have midpoints $e=(U_y\mp U_x)/2$ and radius $n-1$. The extra label is $ne$ in each interval, so $|e|\le1$. The two midpoints have opposite parity. Consequently one is zero and the other is $\pm1$.

The extra label $\pm n$ is at an extreme of its interval and belongs to a unique corner square, which must carry a queen. The other diagonal of that corner has label zero since its label equals the midpoint of the other interval. There are two occurrences of zero in this family. Delete the corner queen and its row and column. The queen's only attacking line into the remaining board was the diagonal already occupied by the other queen, which survives because all occupied rows and columns are distinct. This gives a dominating set of $k-1$ on $Q_{2k-1}$. An odd board admitting $(n'-1)/2$ queens has $n'=3$ or $11$. This proves the observation. [Weakley, Theorem 2](https://doi.org/10.37236/10617)

If $A=D$, then $B=C$. The coordinate formulas give $X_H=Y_H$ and $X_L=Y_L$, so the observation excludes this case.

## Unequal high radii

Transpose if necessary so that $A>D$. The full frame has extreme columns $\pm A$, while all its rows have absolute value smaller than $A$. Each diagonal hits at most one target on the two extreme columns. There are $2k$ targets and $2k$ queen diagonal occurrences, so every target is hit exactly once, both label families have distinct labels, and neither contains zero.

Let $j$ difference diagonals reach the left side. The other $k-j$ lines reaching it are sum diagonals. On either side the $k$ target row coordinates sum to zero. Summing all diagonal labels at their hits yields $2\sum_q y_q=2A(2j-k)$. As $\sum_q y_q=kU_y$, we get $(2h+1)U_y=A(j-2h-1)$. In particular $A$ is **odd**.

## Excluding unit spacing

Suppose $\delta=1$, so that $K=\{1,3,\ldots,2h-1\}$. Neither $D$ nor $D-1$ can be the average of two members of $K$ (allowing a repetition): otherwise one of the expressions $\pm(r-D)$ or $\pm(r-C)$ repeats a coordinate. Every integer from $1$ through $2h-1$ is such an average. Also $D>C>0$, so $D\ge2h+1$.

Put $p=A-2h$, $q=D-2h$ and $d'=A-D$. Since $D$ and $B=A-1$ have opposite row parities, $D$ is odd like $A$. Thus $p,q$ are positive odd integers and $d'$ is even. Write $[a,b]_2$ for the integers from $a$ to $b$ with step two. Substituting the explicit $K$ shows that the *positive* empty sets on the high and low parities are

$$
X_H^+=[p,A]_2,\quad X_L^+=[q+1,D-1]_2,\quad
Y_H^+=[q,D]_2,\quad Y_L^+=[p+1,A-1]_2.
$$

All minority coordinates have absolute value at most $2h-1$, by the diagonal labels. The $h$ minority queens in the high row parity require $h$ distinct odd rows outside $Y_H$. Only $q-1$ odd indices with $|y|<q$ are available, so $D\ge3h+1$. The board width gives $A\le4h+1$, hence $d'\le h$. The number of positive indices common to the empty columns and rows is

$$|X_H^+\cap Y_H^+|+|X_L^+\cap Y_L^+|=2h+1-d'\ge h+1.$$

Every common positive index $w$ gives the four targets $(\pm w,\pm w)$. Both main diagonals are absent, so $\pm2w$ must occur in *each* majority diagonal family. There are only $2h+2$ majority queens. All their sum labels and all their difference labels must therefore consist of complete opposite pairs. The minority labels also sum to zero in each family. This would give zero queen coordinate sums on both axes, whereas $\sum x_q=kU_x$ and $U_x$ is odd. Thus $\delta>1$.

## Excluding larger spacings

For $h=2,4,6$, the established domination numbers at $n=20,36,52$ are $11,19,27$, respectively. We can therefore assume $h\ge8$. Since $2h$ distinct minority columns have indices divisible by $\delta$, we have $2h\le\lceil n/\delta\rceil$. For $\delta\ge5$, the upper bound is at most $\lceil(8h+4)/5\rceil<2h$. Only $\delta=3$ remains. [Neuhaus, abstract and Chapter 2, orders 20 and 36](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf) · [Chan, Theorem 1.1, order 52](https://hexagonmath.org/pdf/2611.01169v1)

Neither $A$ nor $D$ is divisible by three. If $3\mid A$, for example, all $G$ empty high columns would be multiples of three by the coordinate formula for $X_H$, while at least $2h$ distinct multiples of three are occupied by the minority. Their sum $4h+2$ exceeds $\lceil n/3\rceil$. The argument for $D$ uses the high rows. The $G=2h+2$ high empty indices on each axis thus divide equally between residues $1$ and $2$ modulo three, since each coordinate set consists of opposite pairs.

Let $d_i,s_i$ count the distinct majority difference and sum labels of residue $i$ modulo three. Form the four high grids, with columns and rows each restricted to one residue. Each grid has $h+1$ columns and $h+1$ rows. At most two of its $4h$ boundary targets lie on each available diagonal. For equal residues $i$ on both axes we obtain $d_0+s_{2i}\ge2h$, giving one inequality for each $i=1,2$. For the two opposite-residue grids we obtain $d_1+s_0\ge2h$ and $d_2+s_0\ge2h$. Each label family numbers at most $G$, so adding the four inequalities yields $d_0+s_0\ge8h-2G=4h-4$.

A majority queen contributes at most once to $d_0+s_0$ unless both its coordinates are multiples of three. At most $\lceil n/3\rceil-2h$ majority queens can occupy such columns. Hence
$$4h-4\le d_0+s_0\le G+\lceil n/3\rceil-2h
=2+\lceil(8h+4)/3\rceil.$$
This fails for every $h\ge8$ and finishes the proof.
