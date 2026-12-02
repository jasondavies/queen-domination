# Reflection for a centred even square grid

**Theorem.** Let $g=2h\ge6$. Let $X,Y$ be sets of $g$ real coordinates and let $D,S$ be multisets of $g$ difference and $g$ sum labels that cover $X\times Y$ diagonally, with difference $y-x$. Suppose all four coordinate and label sums are zero. Then at least one of the following holds:
$$
 X=-X\quad\hbox{and}\quad D=S,\qquad
 Y=-Y\quad\hbox{and}\quad D=-S.
$$

This applies in particular to the two parity grids served by one colour when that colour's queen-coordinate means equal both empty-coordinate means on each axis. Translate to these means. The same label pools occur on both grids, so the conclusion holds on the same axis for both of them. On an integer board each of those two sets has a single parity. Consequently its reflection centre has an integer board coordinate.

**Proof.** Use the polynomial $\prod_{d\in D}(y-x-d)\prod_{s\in S}(y+x-s)$ and the leading-coefficient functionals on $X,Y$. Write $p_i(Z)=\sum_{z\in Z}z^i$. Normalize the coefficients by
$$
 f_{ij}(b)=\frac{[t^{g+b}](1-t)^{g-i}(1+t)^{g-j}}{(-1)^h\binom{2h}{h}},
 \qquad c(b)=f_{00}(b).
$$
At weight $w$ the available offsets are $1-w\le b\le-1$, on multiplying the covering polynomial by $x^{-1-b}y^{w-1+b}$. The term $H_v(X)H_z(Y)E_i(D)E_j(S)$, for indices summing to $w$, has coefficient $f_{ij}(b+v)$. Here $H,E$ are the generating coefficients of $\prod(1-zs)^{-1}$ and $\prod(1-zs)$ respectively, as in the [wide-grid calculation](bichromatic-eight-unequal.md).

At weight two the odd offset $-1$ gives $p_2(D)=p_2(S)$, since the axis means vanish. Put $p=p_3(D)$, $q=p_3(S)$ and $k=(h+1)/(2(2h-1))$. At the odd and even offsets of weight three we obtain
$$
 p_3(X)=k(p-q),\qquad p_3(Y)=-k(p+q).
$$
Indeed $f_{30}(-1)/c(2)=k$ and $f_{30}(-2)/c(-2)=-k$. At weight four, the odd offsets yield $p_4(D)=p_4(S)$. Lower even label terms are invariant under exchange of the slopes, and a term of weight three cannot contribute in combination with a zero first moment. The coefficient $f_{40}(-1)$ or $f_{40}(-3)$ is nonzero by the coefficient recurrence.

At weight six use an odd offset $b$. The even label terms through degree four coincide between slopes and yield an even polynomial in the column variable. The remaining terms, multiplied by $18$, give
$$
 -3 f_{60}(b)(p_6(D)-p_6(S))+K_b(p^2-q^2)=0,
$$
where
$$
 K_b=f_{60}(b)-2k^2c(b+3)-2k f_{30}(b+3)+2k f_{30}(b).
$$
In detail, $18 E_6(D)-18 E_6(S)=-3(p_6(D)-p_6(S))+p^2-q^2$ after cancelling the lower even parts. The other three terms in $K_b$ come from $H_3(X)H_3(Y)$ and the products of an axis cubic with a label cubic. For $b=-1,-3$, direct binomial expansion gives
$$
 K_{-1}f_{60}(-3)-K_{-3}f_{60}(-1)
 =\frac{9h^2}{(2h-5)(2h-3)(2h-1)^3}\ne0.
$$
Thus $p=q$ or $p=-q$.

Take $p=q$. The column reflection $(X,Y,D,S)\mapsto(-X,Y,S,D)$ agrees with the original input through degree three. At a subsequent degree $v\le g$, induction leaves only the new moments. At the available odd integers $j\in[g+1-v,g-1]$, the [reflection equations](bichromatic-wide-frames.md) are
$$
 {\bf1}_{v\ {\rm odd}}\,[t^{j+v}](1-t^2)^g\,p_v(X)
 =[t^j](1-t)^{g-v}(1+t)^g\,(p_v(D)-p_v(S)).
$$
For even $v\ge4$ the coefficients on the right cannot both vanish at $g-3,g-1$ by the three-term recurrence. For $v=5$ the [two-index determinant](bichromatic-odd-half-frames.md) at the same indices, up to sign and normalization, is
$$
 \frac{5h^2(2h+1)}{4(h+1)(h+2)(2h-3)(2h-1)}\ne0.
$$
For odd $v\ge7$ at least three consecutive odd indices are available and the two-step recurrence again gives independence. Thus all odd column moments vanish through degree $g$ and the two label multisets agree through this degree. Newton's identities give $X=-X$ and $D=S$. When $p=-q$, transpose the grid: its new labels are $-D,S$, whose cubics now agree. This gives the row conclusion. The [symbolic coefficient checks](../code/frame/check_single_repeat_moments.py) include the cubic ratios and the sixth-degree determinant.

## One matched coordinate

Suppose $p_1(X)=p_1(D)=p_1(S)=0$, with $p_1(Y)$ arbitrary. Then
$$
p_3(D)^2=p_3(S)^2.                                                \tag{2}
$$
If $p_3(D)=p_3(S)$, the grid has the column reflection $X=-X$, $D=S$. Indeed the weight-two equation gives $p_2(D)=p_2(S)$ even with this choice of $p_1(Y)$. Comparing the weight-three equations for the grid and its column reflection now gives $p_3(X)=0$. The induction in the theorem applies since the row set is fixed in every comparison.

Here are details of an exact coefficient check for (2). Order the four moments as $X,Y,D,S$ and the $w-1$ rows of the weight-$w$ system by decreasing offset $b=-1,-2,\ldots,1-w$, counting from zero. Solve the following rows for the indicated columns, leaving the other moments at that weight free.

| Weight | Rows | Columns |
|---|---|---|
| 2 | 0 | 2 |
| 3 | 0,1 | 0,1 |
| 4 | 0,1 | 0,2 |
| 5 | 0,1,2,3 | 0,1,2,3 |
| 6 | 0,1,3 | 0,1,2 |

At each step the selected minor is nonzero for every integer $h\ge3$. The first four minors have numerators proportional respectively to $h,h^2,h^2,h^4(2h+1)^2$. The fifth has numerator proportional to $h^3(2h+1)(2h^2-5h-6)$, whose final factor has discriminant $73$. The unused row 2 of the final system, up to sign, is
$$
 \frac{h\,(p_3(D)^2-p_3(S)^2)}{(2h-1)^2(2h^2-5h-6)}=0.
$$
The [exact checker](../code/frame/check_single_repeat_moments.py) computes the minors and the residual with all free moments symbolic.

For example, suppose one colour covers two parity grids. Translate to that colour's queen means. Assume the first grid has column mean zero and the second has row mean zero. The label sums on both grids vanish. If their cubics agree, the first grid has the column reflection just proved. Otherwise (2) gives $p_3(D)=-p_3(S)$. Transpose the second grid to replace $D$ by $-D$ and apply the same result there. Its row class is symmetric and $D=-S$. Both conclusions hold when both label cubics vanish.

## The colour sharing both coordinate means

**Proposition.** Let $m\ge6$ be even. Suppose a bichromatic dominating set of $2m$ queens on $Q_{4m}$ has $m$ empty lines of each parity on both axes. Suppose the two empty column classes have the same mean $\alpha$, the two empty row classes have the same mean $\beta$, and one queen colour has mean coordinates $(\alpha,\beta)$. If the other colour has a different mean on both axes, the placement is impossible.

Use $(\alpha,\beta)$ as origin. Number the column sets $X_0,X_1$ and row sets $Y_0,Y_1$ so that the centred colour covers the two matching indices. It has labels $D_0,S_0$. Write $U,V$ for the sums of queen column and row coordinates in the other colour and $D_1,S_1$ for its labels, with sums $d=V-U$, $s=V+U$. Both $U,V$ are nonzero. The [even-square variance identity](bichromatic-even-square-variance.md) gives $p_2(X_0)=p_2(Y_1)$ and $p_2(X_1)=p_2(Y_0)$. The covariance identity gives $p_2(S_0)=p_2(D_0)$ and $p_2(S_1)-p_2(D_1)=4UV$, since the grid axes are centred.

In the order $X_0,X_1,Y_0,Y_1,D_0,S_0,D_1,S_1$, the first three moment vectors now have the form
$$
\begin{aligned}
 p_1&=(0,0,0,0,0,0,d,s),\\
 p_2&=(a,b,b,a,v,v,w-4UV,w),\\
 p_3&=(0,0,0,0,0,0,d^3,s^3).
\end{aligned}                                                     \tag{1}
$$
For the last line, use the four parity grids and the full grid in the order $X_0Y_0,X_0Y_1,X_1Y_1,X_1Y_0,(X_0\cup X_1)(Y_0\cup Y_1)$. Each provides its two weight-three equations with the multipliers $y,x$. Substitution shows the proposed cubic vector satisfies all ten equations for arbitrary $a,b,v,w$. The zero-indexed rows $0,1,2,3,4,5,8,9$ have determinant
$$
 \frac{-4h^{10}}{729(h+1)^4(2h-1)^4(2h+1)^2(4h-1)^2},\qquad h=m/2,
$$
on the eight cubic moments, proving uniqueness. The [symbolic checker](../code/frame/check_single_repeat_moments.py) verifies both the substitution and the determinant directly over the rational function field.

Both label cubics of the centred colour vanish. The reflection induction in the preceding theorem therefore applies on both axes, giving $X_i=-X_i$, $Y_i=-Y_i$ for both parities. In particular $\alpha,\beta$ are integers.

Complete the other colour's pools to $D'=D_1\cup\{-d\}$ and $S'=S_1\cup\{-s\}$, counting occurrences. Both have odd size $g=m+1$ and vanishing first and third moments by (1). They are both centrally symmetric. Indeed, on the symmetric grid $X_0\times Y_1$ compare their covering polynomial to its image under simultaneous negation of both coordinates. If a first unequal coefficient in either univariate label polynomial occurs at odd depth $r$, then $r\ge5$. The difference of the two covering polynomials vanishes on the grid. Each coefficient of total degree $N=2g-r$ at an index $j$ with $m+3-r\le j\le m-1$ must vanish by interpolation on subsets. These coefficients are proportional to
$$
 [z^j](1-z)^{g-r}(1+z)^g\,\bigl(A+(-1)^j B\bigr),
$$
where $A,B$ are the first coefficient changes of the two pools. The central two coefficients of the displayed binomial product belong to the indicated interval, are equal by reciprocity since $g-r$ is even, and cannot both vanish by the three-term recurrence. Their indices have opposite parity, forcing $A=B=0$. Thus no such depth exists.

Return to board coordinates $0,\ldots,M$, with $M=4m-1$. Every occupied row and column contains one queen. Summing the empty and occupied lines on each axis gives
$$
 U=4m(M/2-\alpha),\qquad V=4m(M/2-\beta).
$$
If $d\ne0$, symmetry of $D'$ forces $d$ to occur in the actual pool $D_1$. Its original board difference label is
$$
 d+\beta-\alpha=M(\alpha-\beta).
$$
Similarly if $s\ne0$, an actual board sum label is
$$
 s+\alpha+\beta=M(1+M-\alpha-\beta).
$$
Hence each of the integers $\alpha-\beta$, $M-\alpha-\beta$ is $0,1$ or $-1$ by the board label ranges. Their sum is odd, so exactly one is nonzero. It forces a board difference label $\pm M$ or a board sum label $0,2M$, respectively. This label belongs to a unique board square, forcing a queen of the second colour in a corner.

The corner queen's other diagonal has centred label zero. Indeed when $\alpha=\beta$ the forced corner has equal coordinates, while when $\alpha+\beta=M$ its coordinates sum to $M$. The corresponding actual label pool is symmetric, since its adjoined label was zero. Its size is even, so zero occurs with even multiplicity. Another queen therefore covers the entire non-tangent diagonal of the corner queen. Delete that corner queen and its row and column. Each remaining square it covered on the remaining board is still dominated. This gives a dominating set of $2m-1$ queens on $Q_{4m-1}$, contradicting the classification that the lower bound $(n-1)/2$ occurs only at orders $3,11$. [Weakley and Finozhenok–Weakley, as cited in the full-board paper](queen-domination.tex)

## Complementary matched axes

Let $n=4m=8h$, $h\ge3$. Suppose the two queen colours have the same mean board row $\eta$, also the mean of one empty row class $R_L$, and distinct mean board columns $t_0,t_1$, also the respective means of the two empty column classes. Suppose $(t_0+t_1)/2=b=(4m-1)/2$, and that the other empty row class $R_H$ has a different mean. Number the colours so that colour $i$ covers column class $i$ against $R_H$ and the opposite column class against $R_L$. These are the complementary matched axes at $v=-u$, $u=\pm1$ in the [parity-mean reductions](bichromatic-eight-means.md). The normalization also covers both signs and the aligned case. For $v=-u$, $u=1$ the shared row sum is $-t$ and $R_L$ is the class with this sum. For $u=-1$ the shared sum is $t$; exchanging the colour and row-class names yields the displayed moment convention. For $t=1$, $v=u=\pm1$, transposition sends the queen sums $(u,-u),(u,u)$ to $(-u,u),(u,u)$, reducing to $v=-u$. If $t=-1$, first reverse the ordinate about the board midpoint, retaining parity class names; this changes $t$ to $1$ and permutes and negates the label families. Equality of the coordinate sum of a queen colour to a single empty column class forces $h$ even: each colour has exactly $h$ odd columns, whereas an empty class of size $2h$ has even sum.

Translate to $(b,\eta)$, scale to column parity sums $1,-1$, and write $2t$ for the high-row sum. In the order $X_0,X_1,R_H,R_L,D_0,S_0,D_1,S_1$ the first moments are
$$ (1,-1,2t,0,-1,1,1,-1). $$
The weight-two identities give equal difference and sum second moments $l_i$ in each colour. Write $a_i=p_2(X_i)$. Solving the same eight independent cubic equations used in (1), the two unused equations give $l_1-l_0=(m-1)(a_0-a_1)$. Now move the column origin for each colour to its own queen mean. In these coordinates its two label pools have mean zero; denote their cubics by $d_i,s_i$. The same cubic solution gives
$$
 d_0+s_0=d_1+s_1,\qquad
 (d_0-s_0)+(d_1-s_1)=-\frac{4(h-1)(2h-1)}h(a_1-a_0).
$$
The [symbolic checker](../code/frame/check_single_repeat_moments.py) evaluates these expressions with free second moments.

The one-matched-axis lemma gives $d_i^2=s_i^2$. If one colour has the row reflection, then $d_i+s_i=0$ in both colours. Applying the lemma to the transposed low-row grid of each colour gives the common row reflection about $\eta$. Otherwise both colours have the column reflection about their own means, with equal sums and differences in those coordinates.

### Excluding common row reflection

Transpose the board, take $\eta$ as the origin on the reflected axis, and keep raw coordinates on the other axis. Then $\eta$ is an integer, since the low empty class has a single board parity. The full common label multiset covers the grid with the $k=2m$ empty coordinates $C$ on the other axis and the symmetric hull $J$ of the actual empty coordinates on the reflected axis. Its size is $k,k+1$ or $k+2$ by the perimeter bound. Exactly the high class can gain reflected partners. The common label mean is the midpoint $b$, since the total occupied coordinate mean on the other axis is $b$.

A hull of size $k$ would make both the empty and occupied axes have mean $\eta$, contradicting $\eta\ne b$. For a hull of size $k+2$, the two added indices have sum $k(2\eta-(2k-1))$ in coordinates relative to $\eta$. Each absolute value is at most $(2k-1+|2\eta-(2k-1)|)/2$. Thus $|2\eta-(2k-1)|=1$; by a board reflection take $\eta=k-1$. The largest radius $A$ is at most $k-1$, since $A=k$ would require the two additions $-k$ and zero, whereas an even-sized symmetric hull contains no zero. The enlarged parity class has $m+2$ members, the other $m$. Apply the [wide-rectangle argument](bichromatic-eight-unequal.md) with these two counts. Its symmetric alternatives are excluded by the same boundary descent and board-energy calculation. In the signed-block alternatives $r=1$, $r=m-1$ with odd $C$, and $C=3$ in the final case require $A=k$. All its other exclusions use only the two class sizes, the single occupancy of the other axis, and the upper bound $A\le k$. This excludes the hull of size $k+2$.

If the hull has size $k+1$, it contains zero, so the common label set equals $C$. Thus its labels are distinct. Write the hull as $\{0\}\cup(\pm V)$ with $V$ positive. The [endpoint calculation](bichromatic-odd-quarter-frames.md) uses only cardinalities up to its observation that the lower half has odd size. It gives $|V|=m$, $\{0,2k-1\}\cup V\cup(2k-1-V)=C$, with exactly one member of $V$ greater than the board midpoint. The one added index $j$ satisfies $j=k(2\eta-(2k-1))$, and $0<|j|<2k-1$. Reflecting the board gives $\eta=k-1$ and $j=-k$. Thus $k$ is the largest radius, and the same endpoint calculation gives $C=H\cup(k+H)$ for $0\in H=k-1-H\subseteq[0,k-1]$ with $|H|=m$. The actual empty coordinates about $\eta$ are $0,k$ and $\pm(H\setminus\{0\})$. Put $I=[0,k-1]\setminus H$. The occupied coordinates on this axis are $\pm I$, and on the other axis $I\cup(k+I)$. In the sum of the two squared label families the half-sum equals the sum of the two occupied-axis square sums. Since $I,H$ have the same size and mean $(k-1)/2$, cancellation gives
$$
 \sum_{j\in I}j^2=\frac13\sum_{j=0}^{k-1}j^2.
$$
But the left side is at least $k(k-1)^2/8$, strictly larger than the right side for $k>5$. This excludes common row reflection.

### Two remaining progressions under column reflection

In this case $d_i=s_i$ for both colours. The cubic identities give $a_0=a_1$ and $l_0=l_1$. Thus the two column sets, translated to their own reflection centres $t_i$, have matching first and second moments; the same is true of their label sets $L_i$, taking raw row coordinates and column origin $t_i$. In these coordinates each colour uses $L_i$ as both slopes. Both $t_i$ are integers, by the single parity of each symmetric column set.

In fact the two column shapes are identical, as are $L_0,L_1$. For the induction let $K_i$ be the symmetric translated column sets, $s=t_1-t_0$. Compare $K_0$ to $K_1$ against the same $R_H$ and $K_1+s$ to $K_0+s$ against the same $R_L$. The latter follows by reflecting the columns of one colour's low-row grid. At the first potentially unmatched power $w\ge3$, these comparisons give, on even indices $m+1-w\le j\le m-1$,
$$
 \pm c_{j+w}\Delta K=2f_j\Delta L,\qquad
 c_j=[Z^j](1-Z^2)^m,\quad f_j=[Z^j](1-Z)^{m-w}(1+Z)^m.
$$
The signs are opposite. At odd $w$ the axis difference is already zero; at even $w$ the indicated $c_{j+w}$ is nonzero. At weights 3 and 4 the normalized coefficients $f_{m-2}$ are $h/(4h-2)$ and $h/(4h-6)$ respectively. For $w\ge5$ two consecutive even indices are available and the coefficient recurrence rules out simultaneous zeros there. The induction and Newton's identities give $K_0=K_1=K$ and $L_0=L_1=L$.

Now $s$ is odd, since $t_0+t_1=2b$; take $s>0$ by reflecting the board. In the raw row coordinates the common labels cover
$$ K\times R_H,\qquad ((K-s)\cup(K+s))\times R_L. $$
The second column set has size at most $m+2$. Consequently $K$ consists of at most two maximal arithmetic progressions of step $2s$: each such progression contributes one excess member to the union. If there is one, central symmetry gives $K=s\{-(m-1),-(m-3),\ldots,m-1\}$. The board span of its two translates at centres $t_0,t_1$ forces $s=1$. The enlarged set then contains zero, so $L=R_L$. All occupied row coordinates are means of two members of $R_L$. The two board endpoints are therefore empty, one in each parity class. At the endpoint of $R_L$, coverage requires $m/2+1$ labels at the inward even offsets $0,2,\ldots,m$. At the opposite endpoint of $R_H$, it requires $m/2$ labels at inward offsets $1,3,\ldots,m-1$. These groups are disjoint and exceed $|L|=m$.

If there are two progressions, the enlarged symmetric set has even size $m+2$ and omits zero. Thus $K$ omits $0,\pm s$. A progression fixed by negation would contain $0$ or $\pm s$, so negation exchanges the progressions and both have length $h$. For some $e$ one therefore has
$$
 K=\bigcup_{i=0}^{h-1}\{\pm e+(2i-h+1)s\},\qquad
 (K-s)\cup(K+s)=\bigcup_{i=0}^h\{\pm e+(2i-h)s\}.
$$
The raw empty columns are $t_0+K,t_1+K$, so $2s(h-1)+s\le8h-1$, giving $s\in\{1,3\}$. The low grid is now a lossless $(m+2)$ by $m$ rectangle. Symmetry of both its row and label sets about their common mean $\eta$ would give the excluded common row reflection. Thus the [wide-rectangle theorem](bichromatic-eight-unequal.md) restricts it to the signed-block form (1) there, with the five alternatives (2) and their additional integer moment conditions.

### Excluding the two progressions

Take $e>0$. It is an integer, since the progressions have integer coordinates. Write $A=e+hs$ for the largest radius of the enlarged hull, $a$ for its second radius, $c=(A-a)/2$ and $d=(A+a)/2$. The second largest coordinate is either $A-2s$ from the same progression or $A-2e$ from the opposite progression, so $c=\min(e,s)$ and $d=A-c$. Write row and label coordinates about the midpoint of the low row frame. There exist $1\le r<h$ and $h-r$ signed radii $T$ with distinct nonzero magnitudes strictly less than $a$, such that
$$
\begin{aligned}
 U&=\{\pm(A-2ic):0\le i\le r\}\cup(\pm T),\\
 R_L&=\{\pm(d-2ic):0\le i<r\}\cup(T\pm c),\\
 L&=\{\pm(2i+1)c:0\le i<r\}\cup(T\pm d).
\end{aligned}
$$
Here $U=(K-s)\cup(K+s)$. In these coordinates write $v=\sum T/h$ for the common mean of $R_L,L$. The [wide-rectangle identities](bichromatic-eight-unequal.md) require
$$ r=1,\quad r=h-1,\quad d=2hc,\quad d=(r+1)c,\quad\text{or}\quad d=(h+r-1)c. $$

First take $e<s$. Thus $s=3$, $e=1$ or 2, $c=e$, $d=3h$. Every coordinate of $U$ is $\pm e$ modulo six since $h$ is even. If $r\ge2$, the required coordinate $A-4c$ has residue $-3e$ modulo six, impossible. Hence $r=1$. All elements of $T$ have residues $\pm e$ modulo three, so every label has residue $\pm e$, with both residues present from $\pm c$. The low row set has $h+1$ members of residue zero: its two endpoints $\pm d$, and one of each pair $T\pm c$. The high rows have at least $h$ members of residue zero. Indeed $K$ has $h$ columns of each nonzero residue. High rows of residue $e$ against columns of residue $e$ all require sum labels of residue $-e$, giving at least $h+|R_{H,e}|-1$ such labels if this row class is nonempty, by the elementary sumset cardinality bound. The same applies with signs reversed. If both row classes occur, they have together at most two members since $|L|=2h$. If only one occurs it has at most $h$ members since its required label class has size at most $2h-1$.

As both $y-x$ and $y+x$ avoid zero modulo three in each colour's translated coordinates, every queen has either zero row residue or zero column residue in these coordinates. The two column origins differ by three and the row origin is common, so these are single physical board residues. The available occupied lines in their union number at most $2\lceil 8h/3\rceil-(2h+1)<4h$. This is impossible with $4h$ queens singly occupying their own rows and columns.

It remains that $e\ge s$, $c=s$, $d=e+(h-1)s$. If $e=js$ with $1\le j\le h$, the two progressions in $U$ coincide at some coordinate, which its full cardinality forbids. Thus $d=(h+r-1)c$ would give the forbidden $e=rs$, and $d=(r+1)c$ with $e\ge s$ would give $e=(r-h+2)s$ with integer multiplier between 1 and $h$.

At $r=1$, the wide-rectangle identities give $v^2=(h-1)^2s^2/h^2$. The half-square-sum of $U$ is $(h+1)e^2+s^2h(h+1)(h+2)/3$ from its two progressions. Subtracting $A^2+(A-2s)^2$ gives $\sum T^2$. Hence the centred second moment $z_2$ in the wide-grid equations is this difference minus $(h+1)v^2$. Substitution in its weight-two equation gives
$$
 0=\frac{2(h-1)(e-s)(e-(h+1)s)}{2h-1}.
$$
The [symbolic check](../code/frame/check_wide_block_moments.py) performs the substitution. Since $e=s$ is forbidden, $e=(h+1)s$, which is also the alternative $d=2hc$. In that case $\max K=2hs$. The raw board bound $\max K\le4h-(s+1)/2$ forces $s=1$. Then $A=2h+1$, $a=2h-1$, $d=2h$, and $\max|T|\le2h-3$ by the parity of $U$. The label range has length at most $8h-6$, by the displayed description of $L$. Both extreme board columns are occupied since $\max K=2h$; either one has distance at least $4h-1$ to its queen colour's column centre. The column displacement of each queen is half the difference of two members of $L$. This requires label range at least $8h-2$.

Finally let $r=h-1$. The single member of $T$ has magnitude $|2hs-s-d|=|hs-e|$ by the wide-rectangle identities. Reflect the frame ordinate if needed to put $T=\{e-hs\}$. Then
$$
 L=\{\pm(2j+1)s:0\le j\le h-2\}\cup\{-(2h-1)s,2e-s\}.
$$
If $s=3$, all but at most one label have the same residue modulo three. Each colour then has at most two queens using an exceptional occurrence (one in each slope). All other queens have both labels in the same residue, so their column is congruent to their colour's centre modulo three. The centres coincide modulo three. Thus $4h-4>\lceil8h/3\rceil$ occupied columns would lie in one residue, impossible for even $h\ge4$.

If $s=1$, disjointness of the progressions gives $e>h$, and the board gives $e\le3h$. For $e<3h$ the board's two extreme columns are occupied: $\max K=e+h-1<4h-1$. Again the label range must be at least $8h-2$, but its length is exactly $2(e+h-1)<8h-2$. For $e=3h$ the two classes $t_i+K$ occupy the two outer blocks of empty columns $[0,2h-1]\cup[6h,8h-1]$. Every queen column is therefore within distance $2h$ of its own centre. The label $6h-1$ exceeds every other label by at least $4h+2$, so it must be paired with itself in both slopes of its queen colour. This forces a queen at the same physical row in each colour, contrary to single occupancy. The two progressions, and hence all complementary matched-axis cases, are excluded.
