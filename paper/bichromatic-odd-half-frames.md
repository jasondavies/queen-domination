# Weakley’s conjecture for boards of order 18 modulo 32

Every half-size dominating set on $Q_n$ is monochromatic for $n\equiv18\pmod{32}$. The half-size bound is attained only at $n=18$ in this progression. At orders 82 and 114 the ordinary and independent domination numbers are respectively 42 and 58.

**Frame reduction.** Let $n=4m+2$ with $m$ a positive multiple of four. If a bichromatic set of $2m+1$ queens dominates $Q_n$, then on each axis the two parities have $m+1$ and $m$ empty lines. In particular the alternative $m+2,m-1$ is impossible at every such order.

## Recovering diagonal labels from a reflected grid

**Lemma.** Let $m\ge4$ be even, let $H=-H$ have $m+2$ distinct real elements and let $Y$ have $m-1$ distinct real elements. Suppose $F,G$ are monic real polynomials of degree $m$ such that $F(y-x)G(y+x)=0$ on $H\times Y$. Then $F=G$.

**Proof.** Reflection in $x$ shows that
$$A(x,y)=F(y-x)G(y+x)-G(y-x)F(y+x)$$
vanishes on the grid. Suppose the first coefficient in which $F$ and $G$ differ is that of degree $m-j$, where $1\le j\le m$. Subtracting $G$ from $F$ in both occurrences shows that the highest homogeneous part of $A$ is a nonzero constant times
$$(y^2-x^2)^{m-j}\big((y+x)^j-(y-x)^j\big).$$

Put $N=2m-j$. For each $0\le a\le m+1$ with $0\le N-a\le m-2$, the coefficient of $x^a y^{N-a}$ must vanish. Indeed, interpolate on any $a+1$ columns and $N-a+1$ rows of the grid. The product of the two leading-coefficient functionals extracts precisely that coefficient from a polynomial of total degree $N$.

For odd $a$ the coefficient in question is proportional to $c_a=[t^a](1-t)^{m-j}(1+t)^m$. For $j=1,2$ take $a=m+1$. The odd parts of the two corresponding polynomials are $t(1-t^2)^{m-1}$ and $2t(1-t^2)^{m-2}$, whose coefficients there are nonzero. For $3\le j<m$ the admissible odd exponents include $m-1,m+1$. The differential identity
$$(1-t^2)\frac{d}{dt}\big((1-t)^{m-j}(1+t)^m\big)
=(j-Nt)(1-t)^{m-j}(1+t)^m$$
gives $(a+1)c_{a+1}=jc_a-(N-a+1)c_{a-1}$. Thus $c_{m-1}=c_{m+1}=0$ would force $c_m=0$, then all preceding coefficients to vanish, contrary to $c_0=1$. When $j=m$, the admissible exponent $m-1$ has coefficient $\binom m{m-1}$ in $(1+t)^m$. This proves the lemma.

## The cross grids

The [parity-grid reduction](bichromatic-half-bound-mod16.md) gives $m+1$ majority queens and $m$ minority queens, with all occupied rows and all occupied columns distinct. Both axes have the same empty-line profile. Suppose it is $m+2,m-1$, and write $C_H,R_H$ for the larger column and row sets and $C_L,R_L$ for the smaller ones. The majority covers $C_H\times R_H$ diagonally. The minority covers $C_H\times R_L$ and $C_L\times R_H$ diagonally.

The extremes of $C_H\times R_H$ bound a square. Unequal spans would put $2(m+2)$ targets on the longer span's two extreme lines, with each of the $2(m+1)$ majority diagonal occurrences hitting at most one. The square has $4(m+1)$ boundary targets, so every majority diagonal occurrence covers two and every boundary target is covered exactly once. Use the centre of this square as origin. Its coordinates are integers since each extreme pair has one parity. Neuhaus's Lemma 4.13 applies to this losslessly covered square with an odd number $m+1$ of queens of its colour and $n\ge14$. It gives $C_H=R_H=-C_H$. [Neuhaus, printed pp. 75–76](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=87)

Let $F$ and $G$ be the monic root polynomials of the $m$ minority difference and sum labels, counting multiplicities. Applying the lemma to $C_H\times R_L$ gives $F=G$. Transpose $C_L\times R_H$. Its sum labels are unchanged and its difference labels are negated, so the lemma gives $(-1)^m F(-t)=G(t)$. Both minority label multisets therefore coincide and are invariant under negation. In particular the diagonal coverage of the minority is invariant under reflection of the row coordinate, and covers
$$C_H\times Y,\qquad Y=R_L\cup(-R_L).$$

In the translated coordinates both colours have mean row coordinate zero. Indeed the [grid mean identity](bichromatic-half-bound-mod16.md) applies with equality to both grids using $R_H$, and the even set $R_H$ has mean zero. The occupied rows occur once each, so their coordinates sum to zero. Writing $k=2m+1$ and $s$ for the first board row, the small empty row set consequently has sum
$$T=\sum_{r\in R_L}r=\sum_{r=s}^{s+2k-1}r=k(2s+2k-1).$$
Thus $T$ is odd and $|T|\ge k$. As $R_L$ is a single parity class, its elements are odd.

Diagonal coverage of $C_H\times Y$ by $m$ queens gives $(m+2)/2+\lceil |Y|/2\rceil\le m+1$. Hence $|Y|\le m$. The set $Y$ is symmetric and consists of nonzero odd integers. Its size is even and at least $|R_L|=m-1$, so $|Y|=m$. The one element omitted from $Y$ to form $R_L$ is $-T$, and both $\pm T$ belong to $Y$. Those two rows are separated by at least $2k=n$, exceeding the column span of $C_H$. Each minority diagonal therefore covers at most one of the $2(m+2)$ targets in these rows. There are at most $2m$ minority diagonals, a contradiction.

## Moments of the surviving profile

On each axis use the minority queen mean as origin. The $m$ low empty coordinates on that axis have the same mean by the sharp grid bound. For $i=x,y$, let $l_i$ be the sum of squares of the translated low coordinates and write $h_i,v_i$ for the sum and the sum of squares of the translated $m+1$ high coordinates. Let $a_i$ be the sum of the translated majority queen coordinates. Then
$$
 l_x=l_y,\qquad v_x+h_x^2=v_y+h_y^2,\qquad
 a_x(a_x-2h_x)=a_y(a_y-2h_y).
$$
In particular the two low empty sets have the same variance. The last identity involves only coordinate sums, since all occupied lines occur once.

**Proof.** Write $E$ for the sum of $u^2+v^2$ over the translated minority queens. On a cross grid take the varying column set to be the $m+1$ high coordinates on one axis and the row set to be any $m-1$ of the low coordinates on the other axis. Denote these axes by $i,j$. We claim
$$
 l_j+\frac{E}{m-1}=\frac{m}{m+2}(v_i+h_i^2). \tag{1}
$$
For a finite coordinate set $Z$, its leading-coefficient interpolation functional on the monomial of degree $|Z|+1$ equals $((\sum Z)^2+\sum Z^2)/2$. For the low set with one element omitted, this value is $l_j/2$ independently of the omission, since the full low set has sum zero. For the high set the value is $(v_i+h_i^2)/2$.

Put $L=y^2-x^2$, and write $U_2,V_2,J$ for the sums of $u^2,v^2,uv$ over the minority, respectively, in the axes of this cross grid. The top three homogeneous parts of the diagonal polynomial are $L^m$, zero, and
$$(V_2-U_2)L^{m-1}+(-2U_2x^2+4Jxy-2V_2y^2)L^{m-2}.$$
The interpolation exponents are $m,m-2$. Divide the resulting coefficient identity by $(-1)^{m/2}\binom m{m/2}$. The degree-$2m$ contribution is $l_j/2-m(v_i+h_i^2)/(2(m+2))$, using $\binom{m}{m/2+1}/\binom m{m/2}=m/(m+2)$. In degree $2m-2$, the mixed term has the wrong parity. The three remaining coefficients give
$$(V_2-U_2)/2+\frac{m}{2(m-1)}U_2-\frac{m-2}{2(m-1)}V_2=\frac{E}{2(m-1)}.$$
This proves (1). Interchanging axes shows that $l_i+m(v_i+h_i^2)/(m+2)$ has the same value on both axes.

Use also the [odd-square interpolation identity](bichromatic-balanced-colours.md) for $g$ queens covering a $g$-by-$g$ grid diagonally, where $g$ is odd. On either axis let $A$ be the sum of queen coordinates, $H$ the sum of grid coordinates and $V$ their square sum. The expression $(g+1)(A-H)^2+gV-H^2$ is equal on both axes. Apply this first to the majority and the high grid, with $g=m+1$, and then to all queens on the full empty grid, with $g=2m+1$. Write $d_i=a_i-h_i$. The equalities give two more expressions independent of the axis:
$$(m+2)d_i^2+(m+1)v_i-h_i^2,\qquad (2m+2)d_i^2+(2m+1)(v_i+l_i)-h_i^2.$$
Subtract the first expression from the second, then subtract $(2m+1)(l_i+m(v_i+h_i^2)/(m+2))$. After multiplication by $(m+2)/m$ the result is $(m+2)d_i^2-(m-1)v_i-(2m+1)h_i^2$. Subtracting this from the first expression shows that $v_i+h_i^2$ is independent of the axis. Equation (1) then gives $l_x=l_y$, and the first expression gives equality of $d_i^2-h_i^2=a_i(a_i-2h_i)$.

There is a divisibility consequence in the original board coordinates. Reflect each axis if necessary to make the high empty classes even, and let $U_x,U_y$ be the sums of the low empty coordinates. If $2^t$ is the exact power of two dividing $m$, then both $U_x$ and $U_y$ are divisible by $2^{\lceil(t+1)/2\rceil}$. In fact equal low variances imply $U_x^2\equiv U_y^2\pmod{8m}$, since each of the $m$ odd low coordinates has square $1$ modulo eight. Also $m\sum uv=U_xU_y$ for the minority in the original coordinates. To verify this covariance identity, translate to the minority means and delete one element of the $m+1$ high coordinates from a cross grid. Both interpolation exponents become $m-1$, which is odd. The top-degree contribution vanishes since the low axis has sum zero, degree $2m-1$ vanishes by centring, and only the mixed term $4JxyL^{m-2}$ contributes in degree $2m-2$. Thus $J=0$ in the translated coordinates. Every original minority position has one even coordinate, so $2m$ divides $U_xU_y$. If one sum had 2-adic valuation $s<\lceil(t+1)/2\rceil$, the congruence of squares would force the other to have the same valuation, contrary to $2m\mid U_xU_y$.

## Fourth moments

With the same origins, put $d_i=a_i-h_i$ and $B=h_x^2-h_y^2$. Then
$$ B(h_x^2-d_x^2)=0,\qquad B a_xa_y=0. $$
Consequently either $|h_x|=|h_y|$ and $|d_x|=|d_y|$, or $a_i\in\{0,2h_i\}$ on each axis and $a_i=0$ on at least one. On any axis with $a_i=0$, the two colours share the minority coordinate mean. This mean is an integer by their coprime sizes. When the high empty coordinates are even in the original board coordinates, the common mean is odd: in centred coordinates the occupied lines and low empty lines each sum to zero, hence $h_i=k(2s+2k-1)$ is odd for the integral first board index $s$.

The following gives the coefficient calculation for these identities. It uses arithmetic over the rational function field in $T=m/2$. For a grid $C\times R$ covered by $g$ labels in each family, write $P=\prod_{d\in D}(y-x-d)\prod_{s\in S}(y+x-s)$ and $e=2g-|C|-|R|+2$. At each weight $w=2,3,4$ apply the two interpolation functionals to $x^a y^{w-e-a}P$ for $0\le a\le w-e$. Write $p_j(Z)=\sum_{z\in Z}z^j$, and define $H_i(Z),E_i(Z)$ by extracting $t^i$ from $\exp(\sum_{j\ge1}p_j(Z)t^j/j)$ and $\exp(-\sum_{j\ge1}p_j(Z)t^j/j)$ respectively. The resulting equation is
$$
\sum_{i+j+d+s=w} H_i(C)H_j(R)E_d(D)E_s(S)
[z^{|C|-1-a+i}](1-z)^{g-d}(1+z)^{g-s}=0.
$$
Indeed the grid functionals on exponents $|C|-1+i$ and $|R|-1+j$ have values $H_i(C)$ and $H_j(R)$, while $E_d,E_s$ are coefficients of the label polynomials. We divide each row by $(-1)^{\lfloor g/2\rfloor}\binom g{\lfloor g/2\rfloor}$. Factoring $(1-z^2)^{g-d-s}$ from the coefficient polynomial expresses the remaining binomial ratios as rational functions of $T$.

Use the two cross grids, the high majority grid, the full empty grid, and the low majority grid, in that order. There are eight new moments at each weight, one for each empty coordinate set and each minority or majority diagonal family. Their coefficients are independent of all lower moments. In the lower moments substitute $d_y^2=d_x^2-h_x^2+h_y^2$ from the preceding section. Elimination at weights two, three and four uses minor determinants
$$
\frac{T^2}{16(T+1)(2T-1)},\qquad
\frac{-T^5}{729(T+1)(2T-1)^4(4T-1)^2},\qquad
\frac{T^3(2T+1)^2}{512(T+1)^2(T+2)^2(2T-3)^2(2T-1)^2}.
$$
All are nonzero for $T\ge2$. Two of the resulting fourth-degree equations, expressed as right sides for $0$, are
$$
-\frac{4(T+1)}{(2T+1)^2}B(h_x^2-d_x^2),\qquad
\frac{4T(T+1)}{(2T+1)^2}B a_xa_y.
$$
This gives the two identities. The [symbolic checker](../code/frame/check_odd_half_moments.py) constructs the displayed system, checks the determinants, and verifies both right sides without specializing $T$. From the repository root, the following replays the verification with SymPy 1.14.0 in an isolated environment.

```sh
python3 -m venv /tmp/queen-odd-moments-venv
/tmp/queen-odd-moments-venv/bin/python -m pip install sympy==1.14.0
/tmp/queen-odd-moments-venv/bin/python code/frame/check_odd_half_moments.py
```

## The shared mean and the edge of the board

Suppose $|h_x|\ne|h_y|$, and transpose to put the shared mean on the column axis, so $a_x=0$. There is exactly one such axis. Its common mean, in the board coordinates $0,\ldots,2k-1$, is one of $k-1,k$. The high empty columns together with one additional coordinate outside the board are symmetric about this mean. The low empty columns are already symmetric. When high empty coordinates are even, the common mean is $k$, column zero is high and empty, and the additional coordinate is $2k$.

**Proof.** Keep the origin at the minority means. Write $F,G$ for the minority difference and sum root polynomials. In addition to the two fourth-degree expressions above, the same elimination gives
$$
-\frac{T+1}{2(2T+1)^2}B\big((2T+1)(p_2(D_{\rm maj})-p_2(S_{\rm maj}))+4a_xa_y\big)=0 .
$$
Thus the majority second label moments agree. The minority second label moments agree by zero covariance. The first moments of $F$ and $G$ agree because the minority column sum is zero. Substitution of $d_x=-h_x$, $d_y=\pm h_y$ and $p_2(D_{\rm maj})=p_2(S_{\rm maj})$ into the eight solved third moments gives
$$p_3(C_H)=h_x^3,\qquad p_3(D_{\rm min})=p_3(S_{\rm min}),\qquad p_3(D_{\rm maj})=p_3(S_{\rm maj}).$$
The symbolic checker also verifies these substitutions.

Adjoin the coordinate $-h_x$ to the high column set to form a multiset $Z$ of size $m+2$, with first and third power sums zero. Write $Y=R_L$. For every $y\in Y$, the polynomial
$$(x^2-h_x^2)F(y-x)G(y+x)$$
is divisible by $\prod_{z\in Z}(x-z)$ in the variable $x$. Indeed $F(y-x)G(y+x)$ already contains one factor for each original high column, and $x+h_x$ accounts for the extra occurrence.

We adapt the [wide-rectangle reflection argument](bichromatic-wide-frames.md) to this extra factor. For $4\le r\le m$ apply $L_ZL_Y$ to the displayed polynomial multiplied by $x^{p-2}y^{r-p}$ for each even $p$ with $2\le p\le r$. Compare with the reflected input $-Z,Y,G,F$. Inductively the inputs have equal moments below order $r$. The summand from $-h_x^2$ has weight $r-2$ and cancels identically. Thus writing $j=m+1-p$, $c_j=[z^j](1-z^2)^m$ and $f_j=[z^j](1-z)^{m-r}(1+z)^m$, the remaining equation is
$$
{\bf 1}_{r\text{ odd}}\,c_{j+r}p_r(Z)-f_j\big(p_r(D_{\rm min})-p_r(S_{\rm min})\big)=0 .
$$
The derivation via power sums remains valid for multiset $Z$, using the leading coefficient of the remainder modulo its monic polynomial.

For even $r$, the indices $m-3,m-1$ are available. The two $f$ coefficients cannot both vanish by the three-term recurrence, so the two label moments agree. For $r=5\le m$, the determinant $f_{m-1}c_{m+2}-f_{m-3}c_{m+4}$ divided by $\binom m{m/2}^2$ is
$$-\frac{5T^2(2T+1)}{4(T+1)(T+2)(2T-3)(2T-1)}\ne0.$$
For odd $r\ge7$, at least three successive odd indices are available. The two-step recurrence calculation in the wide-rectangle lemma, at the middle of three such indices, shows $f_j$ and $c_{j+r}$ are linearly independent there. Thus the new odd moment of $Z$ vanishes and the label moments agree. The initial moments through degree three were established above. Newton's identities yield $F=G$. At $r=m+1$ choose $p=2$, so $j+r=2m$. The labels already agree and $c_{2m}\ne0$, giving $p_{m+1}(Z)=0$. All odd moments through its penultimate degree vanish, so $Z=-Z$.

The row and column coordinates of every minority diagonal target can now be reflected in the column axis since $F=G$. In particular $(C_L\cup(-C_L))\times R_H$ is covered. The grid bound gives $|C_L\cup(-C_L)|\le m$, hence $C_L=-C_L$. Also $h_x\ne0$ since it is $2k$ times the board midpoint $\tau$ in the centred coordinates and that midpoint is a half-integer. As $-h_x\in Z$, symmetry puts $h_x$ among the actual high empty columns. The board has radius $k-1/2$, so
$$ (2k-1)|\tau|=|h_x-\tau|\le k-1/2 .$$
Thus $|\tau|=1/2$ and $|h_x|=k$. If the two colours also shared their row mean, the transposed conclusion would give $|h_y|=k$, a contradiction. When the high columns originally have even indices, the common mean is odd as already shown. Of $k-1,k$ only $k$ is odd. It gives $\tau=-1/2$, with original column zero the unmatched high index.

## The extended rectangle

**Lemma.** Suppose $m\ge8$ and $|h_x|\ne |h_y|$. The two diagonal families of each colour coincide in the centred coordinates. On the unshared axis $h_y/k$ is an odd integer of absolute value at least three.

**Proof.** Take $x$ as the unique shared-mean axis. We have $a_x=0$, $a_y=2h_y\ne0$. The quantity $d_y=a_y-h_y=h_y$ is integral: it is the difference of the original majority and high coordinate sums, since those sets both have $m+1$ entries. If $t_y$ is the minority row mean, then $mt_y$ and $(m+1)t_y=\sum R_H^{\rm original}-h_y$ are both integers, so $t_y$ is integral as well.

The majority difference and sum moments also agree in degree four. In the coefficient system above, specialize $d_x=-h_x$, $d_y=h_y$ and $p_2(D_{\rm maj})=p_2(S_{\rm maj})$ before eliminating weight five. The selected minor has determinant
$$
\frac{T^6(T-3)(T-1)(2T+1)^2}
{250000(T+1)^2(T+2)^2(2T-3)^4(2T-1)^4},
$$
nonzero for $T=m/2\ge4$. The [checker](../code/frame/check_odd_half_moments.py) obtains the unused equation
$$
-\frac{(T+1)h_y}{2(2T-1)(2T+1)}
\big(p_4(D_{\rm maj})-p_4(S_{\rm maj})\big)=0 .
$$
The two majority root polynomials therefore agree in their first four coefficients by the preceding section and Newton's identities.

Write $g=m+1$ for their odd degree. Deleting the unmatched index $h_x$ from $C_H$ leaves a symmetric set of size $g-1$. Its grid with $R_H$, of size $g$, is covered by the majority. If the first differing coefficient of the two label polynomials were at depth $r\ge5$, antisymmetrizing in $x$ would force the odd coefficients of $(1-z)^{g-r}(1+z)^g$ to vanish at $g-4$ and $g-2$. Both exponents lie between $g+1-r$ and $g-2$, the admissible interpolation range on this grid. The three-term recurrence rules out these two zeros. Thus the majority difference and sum multisets agree too.

Both colours' diagonals are now invariant under column reflection. Hence their union covers $X\times R$ with $X=C\cup(-C)$ of size $k+1$ and $R$ the $k$ empty rows. The extreme columns are $\pm k$ and the row span is strictly less than $2k$. The $2k$ targets in the two extreme columns require $2k$ distinct diagonals and exhaust all queen diagonal occurrences. For each empty row $y$, the common full label set has exactly one of $y+k,y-k$. Either choice covers both targets on that row, and these pairs of choices are disjoint for different rows. Consequently the label sum minus the empty-row sum is $k$ times a sum of $k$ signs. The common label sum equals the sum of queen row coordinates; this shows that $d_y=h_y$ is an odd multiple of $k$. Since $|h_x|=k$ and $|h_y|\ne|h_x|$, in fact $|h_y|\ge3k$.

## Excluding unequal absolute high sums

**Theorem.** For every $m\ge8$ under consideration, a bichromatic half-size cover must satisfy $|h_x|=|h_y|$ and $|d_x|=|d_y|$.

**Proof.** Retain the conclusions obtained under the contrary assumption, and orient the shared axis so its origin is original column $k$. Write $h_x=-k$ and $h_y=kw$ for the odd integer $w$ with $|w|\ge3$. Let $l=l_x=l_y$, and let $b,f$ denote the square sums of one family of minority and majority labels respectively. The two families coincide within each colour. Set $T=m/2$. One further fifth-weight equation, in the same specialization as above, is the following product times $2h_y/(T^2(T+2)(2T-1)^2(4T+1))$:
$$
\big(m(m-1)h_y^2-(m-1)l-(T+1)b\big)
\big(2(2T-1)l+(2T^2-2T+2)b-T(2T-1)f\big)=0 .
$$
All low empty column coordinates have absolute value at most $k$, so $l\le mk^2$. The minority labels are $y+\varepsilon_y k$ for the low empty rows, with $\varepsilon_y\in\{-1,1\}$. By Cauchy–Schwarz and equality of the low square sums,
$$ b\le l+2k\sqrt{ml}+mk^2\le 4mk^2.$$
Thus $(m-1)l+(T+1)b\le m(3m+3)k^2<9m(m-1)k^2\le m(m-1)h_y^2$. Only the second factor can vanish.

Put $Q=(T+1)(l+b/(2T-1))/T$. The cross-grid second-moment identity gives $v_x=Q-k^2$ and $v_y=Q-k^2w^2$. Since the difference and sum multisets coincide, the sum of $u^2+v^2$ over all queens is $b+f$. Each occupied row and column occurs once. The board midpoints in the centred coordinates are $-1/2$ and $3w/2$, since the sum of all coordinates on the row axis is $a_y+h_y=3kw$. Summing squares of $2k$ consecutive integers on each axis therefore gives
$$
 2Q-k^2(1+w^2)+2l+b+f=\frac{k(4k^2-1)}3+\frac{k(1+9w^2)}2 .
$$
The determinant of this equation and the remaining fifth-weight factor, taken in the order factor then board equation with unknowns $l,b$, is $-2(2T-1)^2$.

Substitute the resulting $l,b$ in the fourth-weight system. To state one of its equations compactly, define
$$
\begin{aligned}
A={}&81(2T+1),\\
B={}&-18\big(256T^4+(144w^2+560)T^3+(422-6w^2)T^2+
(195w^2+133)T+21w^2+15\big),\\
V={}&(192w^2-256)T^3+(240w^2-304)T^2+(54w^2-118)T+15w^2-15,\\
\Delta={}&-15552\,T w^2(2T-1)^4 V .
\end{aligned}
$$
The reduced right side from the $y^2$ equation on the full empty grid at weight four is exactly
$$
\frac{T(4T+1)}{18(2T-1)^4(2T+1)(4T-1)}
\frac{(2Af+B)^2-\Delta}{4A}.
$$
The checker verifies the scaling, leading and linear coefficients and discriminant over $\mathbb Q(T,w)$. At $T=10,w=-3$ the primitive quadratic is $63 f^2-2{,}981{,}256 f+1{,}684{,}909{,}846{,}768$. All divisors in these eliminations are nonzero for $T\ge4$. Since $w^2\ge9$, every coefficient of $V$ as a polynomial in $T$ is positive. Thus $\Delta<0$ and the displayed right side cannot vanish. This contradiction proves the theorem.

## Orders congruent to 18 modulo 32

**Corollary.** Every half-size dominating set on a board of order $n\equiv18\pmod{32}$ is monochromatic. On this progression the half-size bound is attained exactly at $18$. In particular, $\gamma(Q_{82})=i(Q_{82})=42$ and $\gamma(Q_{114})=i(Q_{114})=58$.

**Proof.** For $n\equiv18\pmod{32}$ the [modulo-four classification](bichromatic-odd-half-quarters.md) places the larger even residue class of empty lines in opposite residues on the two axes, and the two odd residue counts on each axis are $m/2,m/2$. Use board indices $0,\ldots,n-1$ with the high empty classes even. Let $H_i,L_i$ denote the original coordinate sums on the high and low empty lines, and $W=k(2k-1)$ the board coordinate sum. The low sums are $0$ modulo four, since each low class has $m/2$ entries in each odd residue. The high sums differ by two modulo four since the counts of coordinates of residue two have opposite parities. Also
$$d_i=W-2(H_i+L_i)$$
because the minority and its low empty class have equal coordinate sums, and the majority and high empty class have equal sizes. Thus $d_x,d_y$ are odd, congruent modulo four, and different modulo eight. They are neither equal nor negatives of one another. The second-moment identity $d_x^2-h_x^2=d_y^2-h_y^2$ yields $|h_x|\ne|h_y|$.

This contradicts the theorem for $m\ge8$. Order $18$ is covered by the complete small-order search cited by Weakley immediately before Conjecture 4. The [monochromatic classification](queen-domination-half-bound.tex#L98) then gives the equality characterization. Weakley supplies independent covers at orders 82 and 114 of sizes 42 and 58 respectively, attaining both new lower bounds. [Weakley, Conjecture 4 and Proposition 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i2p50/pdf)

## The remaining $17$-by-$17$ grid at order 130

In the [order-130 residue notation](q130-square-profile.md), suppose $(d_0,s_0)=(17,16)$. Let $X,Y$ denote the column and row residue classes with 17 empty coordinates. Their residues modulo four coincide, so their grid uses the 17 difference occurrences of residue zero and the 16 sum occurrences of residue zero. Its spans are equal, since the two extreme lines on the longer axis would otherwise require 34 diagonal labels. Its 64 boundary targets allow just two losses among the 66 possible incidences.

Centre the two coordinate sets at the midpoints of their extreme indices, and write $w$ for the common half-span. Their multisets of absolute coordinates coincide. To see this, for $0\le r<w$ write $a_r,b_r$ for the numbers of interior column and row coordinates of absolute value $r$. The top and bottom sides have $2a_r$ targets at this radius, and the left and right sides have $2b_r$. Any diagonal through one such target intersects the other orientation of side at the same absolute coordinate $r$. It covers at most one target on a horizontal side and at most one on a vertical side. At least $2\max(a_r,b_r)$ labels are therefore required at radius $r$. The corners require at least two further labels. Since $\sum a_r=\sum b_r=15$, any mismatch would require at least $2\cdot16+2=34$ labels.

The central difference diagonal is occupied. If it were absent, the two corners on it would require both tangent sum diagonals. The other two corners would require at least one more label. Only 30 occurrences would then remain for the 60 interior boundary targets. Thus the remaining corner label must be the central sum diagonal, and every interior label hits both a horizontal and a vertical boundary target, each exactly once. At radius $r$, a difference line from the top side goes to the left, and one from the bottom goes to the right. Sum lines connect the top to the right and the bottom to the left. Since the top and right target counts are both $a_r$, subtracting their common top-to-right sum-line count shows that the numbers of top-to-left and bottom-to-right difference lines agree. The total number of difference lines at every radius is therefore even. All 17 difference occurrences would be interior, an impossibility.

This grid fixes the sum of its difference labels:
$$\sum_{d\equiv0\pmod4} d=\sum_{y\in Y}y-\sum_{x\in X}x.$$
To see this, apply the two leading-coefficient functionals on $X,Y$ to the product of the 33 diagonal factors. With $L=y^2-x^2$, the degree-33 part is $(y-x)L^{16}$. Its contribution is $\binom{16}8(\sum Y-\sum X)$. In degree 32 the difference sum multiplies $-L^{16}$, while the sum-label sum multiplies $-(y-x)^2L^{15}$. The latter polynomial has zero coefficient at $x^{16}y^{16}$ since $\binom{15}7=\binom{15}8$. This proves the displayed identity, including when labels repeat.

There is also a common variance for the four minority label classes $D_1,D_3,S_1,S_3$, each counted with its 16 occurrences. For an equally sized pair of difference and sum multisets choose any bijection between them and let their intersections be 16 virtual queen positions. The diagonals of these positions cover the corresponding residue grid. For each odd row residue paired with the 17-element column class, the grid has size $17\times16$. For each odd column residue paired with the 17-element row class, its transpose has this size as well. Each such grid forces the covariance of the 16 virtual queen coordinates to vanish. Indeed, centre the axes at their means for those virtual queens. The 16-element grid axis has zero sum by the grid mean identity. Restrict the 17-element axis to any 16 elements. With both interpolation exponents 15, the degree-32 term $L^{16}$ contributes zero since the 16-element grid axis is centred. Degree 31 vanishes since the virtual queen means are zero. In degree 30 only the mixed term $4xyL^{14}\sum uv$ can contribute, with nonzero coefficient. Hence $\sum uv=0$ after centring.

For a virtual position formed from $(d,s)$, its coordinates are $u=(s-d)/2$, $v=(s+d)/2$. Its covariance identity is therefore $\operatorname{Var}(S)=\operatorname{Var}(D)$, where each variance uses the 16 available labels. On the even columns both same-residue pools $(D_1,S_1),(D_3,S_3)$ occur, and on the odd columns both opposite-residue pools $(D_1,S_3),(D_3,S_1)$ occur. Thus all four variances agree, regardless of the chosen bijections. The [17-element square exclusion](q130-peak.md) eliminates this last residue signature by a finite calculation.

## Identical row and column sets in the equal-sum case

At the remaining orders $n\equiv2\pmod{32}$ orient the two high classes to be even. Write $E_i$ for the total of the empty indices on axis $i$ in the original coordinates and $U_i$ for the low-index sum. The low indices have even total and the high indices are even, so the two $d_i=k(2k-1)-2E_i$ have the same odd residue modulo four. Thus $|d_x|=|d_y|$ implies $d_x=d_y$, hence $E_x=E_y=E$. As $h_i=E-kU_i/m$, either $U_x=U_y$ or $2mE=k(U_x+U_y)$. In the latter case $k\mid E$.

**Proposition.** If $U_x=U_y$, the sets of empty rows and empty columns at each parity coincide in board coordinates. Each colour's difference labels form a multiset invariant under negation.

**Proof.** Centre the axes at their minority means, which are equal. The first moments of corresponding high and low sets agree, and $a_x=a_y$, so the difference labels of each colour have sum zero. Compare the five grid identities above to their transposes. Transposition exchanges the two high sets and the two low sets, negates the difference labels and preserves the sum labels. We show inductively that this transformation preserves each root multiset's moments.

At weight $r$ let $H,L$ stand for the differences between the corresponding column and row power sums, and $u,v$ for the changes in the minority and majority difference moments (zero at even $r$ and twice the moment at odd $r$). For a grid with $g$ labels per family put $c_j=[z^j](1-z^2)^g$ and $f_j=[z^j](1-z)^{g-r}(1+z)^g$. Given equality of all lower moments, comparison of interpolation with its transpose yields
$$c_{j+r}\,\Delta C+c_j\,\Delta R-f_j\,\Delta D=0,$$
where $(\Delta C,\Delta R,\Delta D)$ is $(H,-L,u)$ for high columns against low rows, $(H,-H,v)$ for the high square, and $(H+L,-H-L,u+v)$ for the full square. Here $j=|C|-1-a$ with $0\le a\le r-2g+|C|+|R|-2$. This is the single-new-moment part of the weight equation in the fourth-moment calculation. When a label family has already been identified by all power sums through its cardinality, its change is zero at every higher weight and its $f_j$ term is dropped.

For even $2\le r\le m$, use the high square $g=m+1$, $j=g-1$. Its equation is $(c_{j+r}-c_j)H=0$. At $r=2$ these coefficients have opposite signs; at higher even $r$ the first has strictly smaller magnitude. Thus $H=0$. The cross grid at $j=m$ then gives $L=0$.

For $r=3$ take the cross grid at $j=m,m-1$, the high square at $j=m$, and the full square at $j=2m$, in this order. After dividing each row by $(-1)^{\lfloor g/2\rfloor}\binom g{\lfloor g/2\rfloor}$, direct binomial expansion gives determinant
$$-\frac{3T^2}{2(2T-1)^2(4T-1)},\qquad T=m/2,$$
with columns $H,L,u,v$. This proves equality at degree three.

For odd $5\le r\le m+1$, first take the high square, $g=m+1$, at odd indices $j$. Its equations have columns $c_{j+r},-f_j$ for $H,v$. At $r=5$ the determinant for $j=g-2,g-4$, with the same binomial normalization, is $-5T(T+1)/(2(2T-1)(2T-3)(T+2))$. For $r\ge7$ there are at least three successive odd indices $g-2,g-4,g-6$. The [two-step coefficient recurrence](bichromatic-sharp-squares.md) excludes proportionality of these columns: on the middle index it would give $r^2<0$. Thus $H=v=0$. In the cross grid, for $r\le m$, take $j=m-1,m-3$. Both are odd, so only $f_j u$ can contribute. The coefficients cannot both vanish by the three-term recurrence, giving $u=0$. At $r=m+1$ the minority labels are already identified by Newton's identities. Finally $j=m$ in the cross grid gives $L=0$.

Newton's identities identify both pairs of axis sets, as well as the difference multisets and their negatives. The original column and row origins are the same, so the conclusion holds on the board. $\square$

## Opposite centred high sums

Suppose instead that $h_y=-h_x\ne0$ and $d_y=d_x=d$. Write $E$ for the common sum of the empty indices on each original board axis, and $e=E/k$. Then $e=k-1$, and the original empty row and column sets satisfy
$$R_H=2k-2-C_H,\qquad R_L=2k-2-C_L.$$
In particular reflecting the rows about the board midpoint changes the full empty-row set into the full empty-column set translated by one.

**Proof.** Start in minority-centred coordinates and abbreviate $l=l_x=l_y$, $b=p_2(S_{\rm min})$ and $f=p_2(D_{\rm maj})$. Put
$$\Phi=2(2T-1)l+(2T^2-2T+2)b-T(2T-1)f.$$
In the weight-four calculation, substitute $h_y=-h_x$ and $d_y=d_x$. The sum of the reduced right sides from the $y^2$ and $x^2$ equations on the full empty grid is
$$\frac{8d h_x\Phi}{(2T-1)(2T+1)(4T+1)^2}.$$
Since $d$ is an odd integer, $\Phi=0$. At degree three the same specialization gives
$$
\begin{aligned}
p_3(C_H)+p_3(R_H)=p_3(C_L)+p_3(R_L)
  &=\frac{2d(T+1)\Phi}{T(2T-1)(4T+1)},\\
p_3(S_{\rm min})&=-\frac{2d\Phi}{T(4T+1)} .
\end{aligned}
$$

Compare the minority grid $C_H\times R_L$ to the image of $C_L\times R_H$ under $(x,y)\mapsto(-y,-x)$. This transformation negates the sum labels and preserves the difference labels. The two inputs have matching first and second moments by the high-sum assumption and the second-moment theorem. The displayed equations prove matching third moments.

Suppose inductively that all lower moments agree. For $4\le r\le m$ let $H,L,S$ be the changes in the $r$th moments of the high coordinates, low coordinates, and minority sum labels, respectively. As in the preceding section, put $c_j=[z^j](1-z^2)^m$, $f_j=[z^j](1-z)^{m-r}(1+z)^m$. The cross-grid equations are
$$c_{j+r}H+c_jL-(-1)^j f_j S=0,\qquad m+1-r\le j\le m.$$
At even $r$, $S=0$. Take $j=m-2,m$. The ratios $c_{j+r}/c_j$ at these two indices have different magnitudes by the successive-binomial-coefficient formula, so $H=L=0$. At odd $r\ge5$ use $j=m-4,m-2,m$, all even. The columns $f_j,c_j$ are linearly independent: replacing $j$ by $j'=2m-r-j$ gives $f_{j'}=-f_j$ and $c_{j'+r}=c_j$. These are three consecutive odd indices, where the two-step recurrence in the [wide-rectangle lemma](bichromatic-wide-frames.md) excludes proportionality. Thus $S=L=0$; at $j=m-1$ we then have $c_{j+r}\ne0$, giving $H=0$. At $r=m+1$ the two sum-label multisets already agree by Newton's identities. Taking $j=m-1$ in the cross-grid equation gives $H=0$. Hence the two centred high sets, and the two centred low sets, are negatives of one another. The minority sum-label multiset is symmetric as well.

Return to original board indices and write $t_x,t_y$ for the minority means. The empty coordinate sum on axis $i$ is $h_i+kt_i=E$. Hence $t_x+t_y=2E/k=2e$. Since $mt_x,mt_y$ are integers and $\gcd(2m,k)=1$, we get $k\mid E$. The high-coordinate sum on either axis is even, and the sum of $m$ odd low coordinates is even; thus $e$ is an even integer. In board coordinates the reflected row sets are $2e-C_H,2e-C_L$, respectively.

In minority-centred coordinates the full empty grid now has the form $X\times(-X)$, $|X|=k$. It is invariant under $(x,y)\mapsto(-y,-x)$. When a target needs a sum diagonal, its reflected target needs the opposite sum label on account of their common difference. Consequently the grid remains covered after keeping only the distinct sum labels present together with their negatives. Zero must occur among them: otherwise the $k$ points $(x,-x)$ would require $k$ distinct difference labels, all from the single colour of the raw board antidiagonal $x+y=2e$. Each colour has at most $m+1<k$ queens. Thus the retained sum set has odd size. Its size is at most $k-2$, since size $k$ would make the sum of all occurrences zero, whereas it equals $a_x+a_y=2d\ne0$. The square perimeter has $4k-4$ targets, requiring at least $2k-2$ distinct lines. It follows that exactly $k-2$ sum labels were kept and all $k$ difference labels are distinct.

The two discarded sum occurrences total $2d$. Each lies in an interval of radius $2k-1$ about $\varepsilon=2k-1-2e$, since these are board sum labels translated by $t_x+t_y=2e$. Moreover $d=k(2k-1)-2E=k\varepsilon$. The mean of the two discarded occurrences is $d$, so $(k-1)|\varepsilon|\le2k-1$. Since $k>2$ and $\varepsilon$ is odd, $|\varepsilon|=1$. Of the possibilities $e=k-1,k$, only $k-1$ is even.
