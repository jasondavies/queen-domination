# Equal empty-line parity counts on boards of order divisible by eight

**Theorem.** Let $m\ge2$ be even. A bichromatic dominating set of $2m$ queens on $Q_{4m}$ must have exactly $m$ empty lines of each parity on each axis. In particular every occupied row and every occupied column contains exactly one queen.

## A rectangle with two more columns than rows

Let $m\ge3$ be an integer and put $g=2m$. Let $X=-X,R$ be real coordinate sets of sizes $g+2,g$, and let $L$ be a set of $g$ real labels serving as both difference and sum labels on $X\times R$. Write $A>a$ for the two largest positive elements of $X$. Translate the rows and labels together so that $\min R=0$, and write $W=\max R$. The [wide-frame span lemma](bichromatic-wide-frames.md) gives $W\le A+a$. If $W<A+a$, the rows and labels are centrally symmetric about $W/2$. We describe $W=A+a$.

Write $C=A-a$, $D=A+a$. The vertical span is smaller than $2A$, so the two extreme columns use every diagonal exactly once. The $4g$ boundary targets use every diagonal twice. In particular each diagonal also hits an open horizontal side. The extreme columns place every label in $[-A,a]\cup[A,D+A]$. The corner labels $a,A$ are forced because the alternative diagonals are tangent. For each interior column radius $p<a$, the bottom side needs one of $p,-p$, and the top needs one of $D+p,D-p$. All these hits are distinct. Thus there are two signed choices $U,V$ of the same $m-1$ inner radii, with
$$
 R=\{0,D\}\cup(A+U)\cup(a+V),\qquad
 L=\{a,A\}\cup U\cup(D+V).
$$
The formula for $R$ follows from the vertical-side hits.

For $b\in U\setminus V$, its negative is in $V\setminus U$. On row $A+b$ at radius $a$, the candidate $D+b$ is unavailable, so $C+b\in L$. Likewise row $a-b$ forces $D-(C+b)\in L$ since $-b$ is unavailable. If $C+b\ne a$, then $C+b<A$ and $D-(C+b)>a$. The two required labels belong to $U$ and $D+V$, respectively, using the gap $(a,A)$ and exclusion of $A$ in the first expression. Thus $C+b\in U\setminus V$. Repeating these steps shows
$$
 U\setminus V=\{a-iC:1\le i<r\}
$$
for some $1\le r\le m$, including the empty set when $r=1$.

Put $c=C/2$, $d=D/2$ and $T=U\cap V$. Then $|T|=m-r$. With rows and labels centred at the frame midpoint $d$, the three sets have the following form. All the indicated occurrences are distinct within each set.
$$
\begin{aligned}
 X&=\{\pm(d+c-2ic):0\le i\le r\}\cup(\pm T),\\
 R-d&=\{\pm(d-2ic):0\le i<r\}\cup(T\pm c),\\
 L-d&=\{\pm(2i+1)c:0\le i<r\}\cup(T\pm d).
\end{aligned}                                                    \tag{1}
$$
In particular $\lvert t\rvert<a$ for $t\in T$, and all these absolute values are nonzero and distinct.

## Interpolation identities for the common signs

Let $u=\sum T/m$, the mean of both rows and labels in (1) relative to $d$. If $u=0$, then $T$ is empty. Otherwise at least one of the following five equalities holds.
$$
 r=1,\qquad r=m-1,\qquad d=2mc,\qquad d=(r+1)c,\qquad d=(m+r-1)c.       \tag{2}
$$
Three of them have the following additional consequences.
$$
\begin{array}{c|c}
 r=1 & (mu)^2=(m-1)^2c^2\\
 r=m-1 &(mu)^2=(2mc-c-d)^2\\
 d=(m+r-1)c &(mu)^2=(m-r)^2c^2 .
\end{array}                                                        \tag{3}
$$

Here are the coefficient calculation and its symbolic verification. For a set $B$ of size $s$ let $H_i(B)=[w^i]\prod_{b\in B}(1-wb)^{-1}$ and $E_i(B)=[w^i]\prod_{b\in B}(1-wb)$. Set $Y=R-d-u$, $K=L-d-u$, so all three inputs $X,Y,K$ have mean zero. Define
$$
 f_{ij}(b)=\frac{[t^{2m+b}](1-t)^{2m-i}(1+t)^{2m-j}}{(-1)^m\binom{2m}{m}}.
$$
If $0\le1-b\le h$, the following quantity vanishes:
$$
 B_h(b)=\sum_{i+j+v+w=h}E_i(K)E_j(K)H_v(X)H_w(Y)f_{ij}(b+v).
$$
Indeed the covering polynomial $P=\prod_{l\in K}(y-x-l)(y+x-l)$, multiplied by $x^{1-b}y^{h-1+b}$, vanishes on $X\times Y$. Apply the product of the two leading-coefficient remainder functionals. On $x^{s-1+i}$ the one-variable functional for a set of size $s$ is $H_i$ of that set. This gives the displayed identity.

First suppose $u=0$ and $T$ is nonempty. Some odd power sum of $T$ of degree $h\le |T|$ is nonzero, by Newton's identities and the distinct nonzero absolute values. Take the least such $h$. Since $\sum T=0$, we have $h\ge3$. Both $Y$ and $K$ have the same first nonzero odd power sum, equal to twice that of $T$. Thus $B_h(b)=0$ for every even $b$ in $[1-h,1]$ forces $f_{00}(b)=2f_{h0}(b)$: every lower-weight product contains a vanishing odd moment. For $h=3$, direct expansion at $b=0$ gives $f_{30}(0)=-(g+2)/(4(g-1))$, whereas $f_{00}(0)=1$.

For odd $h\ge5$ the coefficient vectors cannot be proportional. To see this, set $N=2g-h$, $F_j=[t^j](1-t)^{g-h}(1+t)^g$, $s_j=[t^j](1-t^2)^g$. Reversing the coefficients takes $F_j$ to $-F_{N-j}$ and $s_j$ to $s_{2g-j}$. Thus proportionality of $F_j,s_j$ at the available even indices would imply proportionality of $F_i,s_{i+h}$ at three consecutive odd indices in $[g-h,g-1]$. At the middle index $i$, the [two-step coefficient recurrence](bichromatic-wide-frames.md) for $F$ would give
$$
 h^2=h\left(\frac{(i+1)(N-i)}{i+h+2}-(N-i+1)\right)<0.
$$
This rules out $u=0$ for nonempty $T$.

For $u\ne0$, put $z_j=\sum_{t\in T}(t-u)^j$, so $z_0=m-r$, $z_1=ru$. Equations $B_2(0)=B_3(0)=0$ successively determine $z_2,z_3$. For $h=4,5$ put
$$
 J_h=[z_h]B_h(-2)\,B_h(0)-[z_h]B_h(0)\,B_h(-2),
$$
where the bracket denotes the linear coefficient, and substitute the values of $z_2,z_3$. Write
$$
 Q=c^2(m^3-4m^2+3mr^2+2m-2r^2)
   +cd(-3mr+3m-r^2+2r-1)+d^2(r-1).
$$
Expansion gives
$$
 J_5=\frac{16r u(c+d)(cr-d)}{(m+1)(2m-3)(2m-1)}
        \bigl(m^2(m-2)u^2-Q\bigr).
$$
The factor $cr-d$ cannot vanish: if $d=cr$ then the last signed column coordinate $d+c-2rc$ in (1) is $-a$, repeating a column radius already present (and $r=1$ would give $a=0$). Substitute $u^2=Q/(m^2(m-2))$ into the fourth-weight equation. It gives
$$
 J_4=\frac{10m(2c+d)(2m+1)(r-1)(2mc-d)(r+1-m)((r+1)c-d)((m+r-1)c-d)}
 {(m-2)(m+1)^2(m+2)(2m-3)(2m-1)}.
$$
Since $J_4=0$, this proves (2). Substituting the three specializations in $Q/(m-2)$ gives (3). The [symbolic checker](../code/frame/check_wide_block_moments.py) expands the common coefficient formula for all four weights using exact rational functions.

## Applying the identities on the board

At $m=2$ the established domination number of $Q_8$ is five. Assume $m\ge4$. If a parity class of empty columns has size at least $m+2$, the [parity-grid and reflection reductions](bichromatic-wide-frames.md) give exactly $m+2$ columns in that class, $m$ empty rows of each parity, and $m$ queens of each colour. The high column class already has its full reflection about its integer centre. After adjoining reflected empty columns of the other parity, the complete grid has sizes $2m+2,2m$, with common sum and difference labels. Its centre in original board coordinates is $2m-1$ or $2m$. Indeed the sums of the at most two adjoined or excess column coordinates give $2m(2t-(4m-1))$ for column centre $t$, as in the [column-sum calculation](bichromatic-odd-quarter-frames.md). Reflecting the board permits $t=2m-1$. Thus $A\le2m$, and if $A=2m$ then $A$ lies in the low column class: its reflected column $-2m$ is off-board. There are $m-1$ distinct positive inner radii below $a$, giving $a\ge m$.

The full empty rows have mean $(4m-1)/2$, by the grid mean identity and single occupancy of every occupied row. If $W<D$ the full rows and labels are centrally symmetric by the span lemma. The same holds for $T=\varnothing$ in (1). Both cases give the [symmetric wide-frame contradiction](bichromatic-wide-frames.md): symmetry and boundary saturation force consecutive odd multiples of the corner label, then the occupied-row range and the sum of squares force every queen onto the centre column. We may therefore use (2) and (3) with $u\ne0$. The board row mean gives
$$
 2u=4m-1-2y_0-D,                                               \tag{4}
$$
where $y_0$ is the smallest empty row in board coordinates.

* If $r=1$, equations (3) and (4) give $m\mid C$. Since $0<C\le m$, this forces $C=m$, $A=2m$ and $a=m$. The inner radii are exactly $1,\ldots,m-1$, so the even radii $2,4,\ldots,m,2m$ constitute the high class. This contradicts the preceding restriction on $A=2m$.
* If $d=2mc$, then $A=(2m+1)C/2$. Integrality makes $C$ even, giving $A>2m$.
* If $d=(r+1)c$ and $r\ge2$, the column entries at indices $2$ and $r$ in (1) are negatives of one another. At $r=2$ the common value is zero. Both violate the indicated cardinalities.
* Suppose $r=m-1$, so $T=\{t\}$. The middle line of (3) gives $|t|=|mC-A|$. If $C$ is even, every column in (1) now has the parity of $A$, which is impossible. For $C$ odd, $D$ is odd and (4) makes $t=mu$ a nonzero multiple of $m$. Since $|t|<a<2m$, $|t|=m$. Thus $A$ is a multiple of $m$, hence $A=2m$. Its parity class is low, making $a$ the largest high-class radius. As $r\ge2$, (1) puts $0,2a=D-C$ among the uncentred empty rows. These rows are of the same parity and their separation is the entire high-class diameter $2a$. However, covering their $2(m+2)$ high-column targets needs at least $2(m+2)-2>2m$ diagonals: only the two corner-to-corner lines could serve both rows. This exceeds the $2m$ diagonal occurrences of their colour.
* Finally take $d=(m+r-1)c$ with $1<r<m-1$. Then $A=(m+r)C/2$, $a=(m+r-2)C/2$. The bounds $m\le a<A\le2m$ give $C\in\{2,3\}$. Equations (3) and (4) give $m\mid rC$. If $C=3$, then $r\le m/3$ from the upper bound on $A$, so $r=m/3$ and $A=2m$. The same contradiction on rows $0,2a$ applies.
* For $C=2$ we have $r=m/2$, $D=3m-2$. The $r+1$ column radii $|A-iC|$ comprise the whole high class, and every common radius in $T$ has the other parity. The odd rows of the uncentred frame are precisely $(T+a)\cup(T+A)$, and the label pool for these rows and the high columns is $T\cup(T+D)$. This is itself a lossless $(m+2)\times m$ rectangle. Relative to its pair centres, its rows and labels have offsets $\pm c$ and $\pm d$, respectively. The row span $w=\operatorname{span}(T)+C$ is strictly smaller than $D$, since $|t|<a$. The upper-side hits of the upper label half and the lower-side hits of the lower half give the same multiset of absolute interior column radii. If $t_*$ is the midpoint of the extrema of $T$, these multisets are $|T-t_*+(D-w)/2|$ and $|T-t_*-(D-w)/2|$. Equating their even power sums forces all odd moments of $T-t_*$ to vanish. Thus this local rectangle has symmetric rows and symmetric labels. The [symmetric wide-frame descent](bichromatic-wide-frames.md) therefore makes its $m$ labels an arithmetic progression. Its two disjoint ordered halves are $T,T+D$, so its step is $D/(m/2)=6-4/m$. All labels have the same integer parity, so the step must be an even integer, impossible for $m\ge4$.

This exhausts (2) and excludes a column parity class of size $m+2$.

## Two repeated column occurrences

The remaining unequal-column profiles, after transposition, have $m+1$ empty columns of one parity, and $m$ empty rows of each parity. If the other column class also has $m+1$ members, the full empty grid is again $(2m+2)\times2m$. The wide-rectangle reflection lemma gives a symmetric column set and common labels in centred column coordinates. The column centre is the board midpoint: both parity classes have odd cardinality, and reflection about an integer would fix a point in each one, which is impossible. The [column-sum formula](bichromatic-wide-frames.md) therefore gives the midpoint. Thus every column radius is a half-integer, and $A\le2m-1/2$.

If the full rows and labels are symmetric they are centred on the board row midpoint, by the mean identity. The symmetric wide-frame descent then makes every centred label an odd multiple of $A-W/2$, a positive integer because the row midpoint and the column radii are half-integers. The average of any two such labels is an integer, whereas every queen row has half-integer coordinate in this frame. Hence (1)–(4) apply with $u\ne0$.

Since $2\sum T=m(4m-1-2y_0-D)$ is even while each $2t$ is odd, $m-r$ is even. This eliminates $r=1,m-1$. It also eliminates $d=(m+r-1)c$, which would give integral $A=(m+r)C/2$. The same repeated-radius calculation eliminates $d=(r+1)c$. Finally, if $d=2mc$, then $A=(2m+1)C/2$ forces $C=1$ and $D=2m$. The $m+1$ radii of $X$ use all the half-integers from $1/2$ to $m+1/2$. In particular the two extreme board columns, of radius $2m-1/2$, are occupied. On the other hand the lower labels in $U$ have absolute value at most $a-1$ and the upper labels belong to $D+V$ with the same bound on $V$. The corners $a,A$ lie between $1-a$ and $D+a-1$ as well. Thus the spread of the full label set is at most $D+2a-2=4m-3$. A queen in an extreme column would require two labels separated by $4m-1$. This excludes this last case.

Let $N_x,N_y,N_s$ count queens with odd column, odd row and odd sum label, respectively. Since $x+y$ is a queen's sum label, $N_x\equiv N_y+N_s\equiv m+m=0\pmod2$. The profile $m+1,m-1$ with no repeated column would give odd queen-column totals $m-1,m+1$, so is impossible. Consequently an unequal-column profile must have $m+1,m$ empty columns, with precisely one repeated column. The repeat must be in the high empty parity, giving $m$ queen occurrences in either column parity and $m/2$ queens in each coordinate parity cell. On either high-column grid of size $(m+1)\times m$, the mean identity equates the sum of the $m$ queen rows of that colour to the sum of the $m$ empty rows of a single parity. This sum is even, while exactly $m/2$ of the queens have odd row. Thus $4\mid m$ is necessary.

There is a further constraint if the two empty row parity classes have different coordinate sums. For each colour write $U,V,J$ for the sums of queen column coordinates, row coordinates and products of the two coordinates. Apply the [even square-grid covariance identity](bichromatic-balanced-colours.md) to any $m$ high columns and the $m$ empty rows of that colour. The row-coordinate mean identity gives $mJ=UV$. On the grid with the $m$ low columns and the opposite empty row class, the same covariance identity now gives $(\sum C_L-U)(\sum R_{1-j}-V)=0$. Since $V=\sum R_j$, the unequal row sums give $U=\sum C_L$ for both colours.

## One repeated column

We exclude the last unequal profile. Take $m\ge8$, since the [order-16 certificate](q74-domination.tex) excludes the case $m=4$. Write $H,L_x$ for the column parity classes, of sizes $m+1,m$, and $Y_0,Y_1$ for the row classes, both of size $m$. Let $D_j,S_j$ be the difference and sum labels covering $H\times Y_j$, counted with multiplicity. They also cover $L_x\times Y_{1-j}$.

We need two facts about third moments. Centre the rows at the board midpoint. Regardless of the column origin, the eight third moments of
$$
 H,L_x,Y_0,Y_1,D_0,S_0,D_1,S_1
$$
are determined by the first and second moments. Further, if the first moments of the eight sets in this order are $(h,0,v,-v,v,v,-v,-v)$, then
$$
 p_3(H)=h^3,\quad p_3(L_x)=0,\quad p_3(D_j)=p_3(S_j)\quad (j=0,1).       \tag{5}
$$

To verify these facts, use the same interpolation formula as above for the five grids $H\times Y_0,H\times Y_1,L_x\times Y_1,L_x\times Y_0$ and the full grid, using their own label families. For degree $g$ in each slope, $e=2g-|C|-|R|+2$ and weight $w$, use the multipliers $x^a y^{w-e-a}$ in increasing order of $a$. The coefficient of the term $H_i(C)H_j(R)E_d(D)E_s(S)$ is the normalized coefficient of $z^{|C|-1-a+i}$ in $(1-z)^{g-d}(1+z)^{g-s}$ when $i+j+d+s=w$. At weight three the zero-indexed rows $0,1,3,4,6,7,10,11$ give an invertible system on all eight new moments. Its determinant, writing $t=m/2$, is
$$
 \frac{-2t^7}{729(t+1)^2(2t-1)^4(2t+1)(4t-1)^2}.
$$
For the first moments specified in (5), solve first at weight two using rows $0,1,2,3,6$ and column indices $0,1,2,4,6$, leaving $p_2(Y_1),p_2(S_0),p_2(S_1)$ arbitrary. This minor has determinant $-t^4/(16(t+1)(2t-1)^2(2t+1))$. Substituting in the weight-three system gives (5). The [exact symbolic calculation](../code/frame/check_single_repeat_moments.py) verifies both minor determinants and all four identities.

**Equal row sums.** If $\sum Y_0=\sum Y_1$ in board coordinates, the mean identity puts both at the board row midpoint. Reflect the full arrangement about that midpoint, tracking the two reflected row sets in their original order. Reflection leaves each of the eight moment sequences unchanged through degree two: the row sums vanish in centred coordinates, $D_j,S_j$ are interchanged and negated, and the equality of their second moments follows from the zero covariance within each colour. The cubic uniqueness therefore gives $p_3(Y_j)=0$ and $p_3(D_j)=-p_3(S_j)$.

In each individual high-column grid these first three moments force row reflection in every degree. Transpose the grid so that its row set becomes the reflected coordinate set, of size $m$, and the unchanged axis has size $m+1$. At weight $s$, comparison with the reflected input gives the [reflection induction](bichromatic-wide-frames.md) with the odd indices $j\in[m-s,m-1]$. For every even $s\ge4$, the coefficients $[z^j](1-z)^{m-s}(1+z)^m$ cannot vanish at both $m-3$ and $m-1$ by the three-term recurrence. For odd $s\ge5$ there are three consecutive odd indices and the two-step recurrence proves the two coefficient vectors linearly independent. These are precisely the equations for the odd coordinate moment and the difference of the two label moments in the transposed frame. Thus every odd moment of each $Y_j$ through degree $m-1$ vanishes. Newton's identities make each $Y_j$ symmetric about the board row midpoint. Reflection about this half-integer reverses the parity of a board row, whereas every member of $Y_j$ has the same parity. This excludes equal row sums.

**Unequal row sums.** Centre the columns at the shared mean of $L_x$ and each colour's queen columns, established in the previous section. The first moments now have the pattern in (5), since each colour's row sum agrees with its high-grid row set. Put $Z=H\cup\{-h\}$ as a multiset in these coordinates. Its first and third moments vanish by (5). The two label pools of each colour likewise agree through degree three, using zero covariance for degree two. The [augmented high-column reflection lemma](bichromatic-odd-half-frames.md) applies separately to each grid $H\times Y_j$ of size $(m+1)\times m$. Its proof uses only these initial moments, adjoining $-h$ in the column variable and multiplying the covering polynomial by $x^2-h^2$. It gives $Z=-Z$ and $D_j=S_j$ for both colours.

If $h=0$, then $H=-H$. Since $H$ has odd size, the column origin is an actual high-parity board column. Reflecting all empty columns across it preserves the complete diagonal covering, so the grid bound gives at most $2m+2$ reflected columns in all. The hull of $L_x$ has size at most $m+1$. If it had size $m+1$, its extra nonzero coordinate would equal the difference of the coordinate sums of the hull and $L_x$, both zero. Thus $L_x=-L_x$. All $2m+1$ empty columns and the $2m$ queen column occurrences now have the same integral mean $t_0$ in board coordinates. For the index $w$ of the repeated column this gives $(4m+1)t_0=2m(4m-1)+w$, which is impossible since $w\equiv-1\pmod{4m+1}$.

Take $h\ne0$. The adjoined $-h$ is a new column, for otherwise $h$ would also occur twice in the symmetric multiset, although $H$ is a set. We have $h\in H$. At least one pair of opposite coordinates in $Z$ belongs entirely to $H$; its two board indices have the same parity, so the column origin is integral. Thus $Z$ consists of $m+2$ columns of the high parity, and the grid bound forces $L_x=-L_x$ since its reflected hull can have at most $m$ columns. We again have a lossless full wide rectangle with common labels, even after separating by colour. There is one adjoined empty column and one repeat. The [column-sum argument](bichromatic-odd-quarter-frames.md) gives the origin $2m-1$ after a possible board reflection; in particular $A\le2m$. The same symmetric-frame contradiction applies, and the remaining full frame satisfies (1)–(4). If $A=2m$, the off-board index $-2m$ must be the single adjoined high column. We give the corresponding modifications to the arithmetic cases above.

For $r=1$ we still obtain $A=2m$, $a=m$, and $T$ must choose the same sign for all of $1,\ldots,m-1$ to attain $|\sum T|=m(m-1)/2$. Reflect rows to take the positive signs. Equation (4) gives $y_0=0$. The top $m-1$ board rows are occupied. They are also the $m-1$ largest labels $3m+1,\ldots,4m-1$ in each family. Descending from the top row forces its queen's two labels both to equal the row coordinate, since their average is that coordinate and each family uses every label exactly once. This puts $m-1$ queens on the centre column, although there is only one repeat.

The cases $d=2mc$, $d=(r+1)c$ with $r\ge2$, and $C=2$ in the last line of (3) are excluded exactly as above. In the last case the local high class includes the adjoined column; its grids remain covered by the appropriate colour because $D_j=S_j$ individually. If $r=m-1$, an even $C$ still places every column in the same parity. For odd $C$ we again have $|t|=m$ for the single $t\in T$, $A=2m$ and $|mC-A|=m$. Thus $C=1$ or $3$. If $C=1$, $D=4m-1$ is the entire board row span, forcing $u=0$ by (4). If $C=3$, the $2m-2$ labels in the arithmetic block all belong to one residue modulo three in the original frame with minimum row zero: they are $a-iC,A+iC$ with $0\le i<r$ and $A\equiv a\pmod3$. At least $2m-4$ queens use that residue in both label families, so their distinct rows all belong to a single residue modulo three. This exceeds $\lceil4m/3\rceil$ for $m\ge8$.

The final possibility is $C=3,r=m/3,A=2m,a=2m-3,D=4m-3$. Here $12\mid m$. In each residue $j$ modulo three let $T_j$ be the members of $T$ in that residue and put $k_j=|T_j|+r[j=0]$. On translating rows back to minimum zero, the full frame has $2k_j$ rows and $2k_j$ labels in residue $j$, and $k_j+k_{-j}+2[j=0]$ columns. For $k_j>0$, the residue-zero columns against the rows of residue $j$ give $k_0\le k_j$ by the grid bound. The support cannot consist of zero alone: the $m+1$ distinct positive column radii would all be multiples of three at most $2m$. Choose a nonzero $i$ with $k_i$ maximal, possible since $k_0$ is a minimum on the support. In each supported column residue $j$ there are at least $k_0\ge r\ge4$ columns. Against the $2k_i$ rows of residue $i$ one slope alone would require more than $2k_i$ distinct labels, by the sumset bound on the real line. Thus $i+j,i-j$ belong to the support; in particular taking $j=i$ gives $-i=2i$ in the support. All three counts equal $r$, since $k_j\ge k_0\ge r$ and their sum is $m=3r$.

Now use the $2r+2$ columns of residue zero and the $2r$ rows of residue one. These rows are $(T_1+a)\cup(T_1+A)$ and both label families are $T_1\cup(T_1+D)$. The span of $T_1$ is less than $2a$. As in the $C=2$ case, this lossless rectangle has centrally symmetric rows and labels, and the labels form an arithmetic progression of step $D/r=12-9/m$. That step is not integral for $12\mid m$, contradicting integer labels. This excludes the last single-repeat case.

A parity class larger than $m$ forces both empty row classes to have exactly $m$ members by the grid bound and the lower bound of $2m$ empty rows. We have excluded every resulting column profile, and transposition gives the theorem.
