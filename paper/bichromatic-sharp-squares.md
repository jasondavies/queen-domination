# Reflection symmetry of the empty rows at orders 12 modulo 16

Suppose $n=4m$, $m=4l-1\ge7$, and $2m$ queens of both colours dominate $Q_n$. Number the axes from $0$ to $n-1$. Use the orientation of the [balanced-colour reduction](bichromatic-balanced-colours.md), so the larger empty column class $C_H$ consists of $m+1$ even indices with even mean $t$.

**Theorem.** There is a set $K=-K$ of $m+1$ nonzero even integers with $C_H=t+K$. For some even integer $b$ and $h\in K$, the even and odd empty rows are respectively
$$
 R_0=b+(K\setminus\{h\}),\qquad R_1=\{n-1-r:r\in R_0\}.
$$
In particular, reflection in the board midpoint pairs the empty rows exactly. The even empty column pattern and each empty row parity pattern agree up to translation and the deletion of one coordinate.

## Diagonal coverage of an even-sided square grid

**Lemma.** Let $g$ be odd. Let $X,Y,D,S$ be finite sets of real numbers of sizes $g+1,g+1,g,g$. Suppose every $(x,y)\in X\times Y$ has $y-x\in D$ or $y+x\in S$. After translating the axes by their respective means and translating the labels accordingly,
$$
 X=Y=-X,\qquad D=S=-D.
$$

Neuhaus's Lemma 4.13 gives symmetry of the empty coordinates in a losslessly dominated square arising from his board hypotheses. Here the two label sets are arbitrary, which permits application to just one congruence class of each diagonal family. [Neuhaus, Chapter 4](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf)

**Proof.** Pair the difference and sum labels arbitrarily to obtain $g$ points. Their coordinate means equal the corresponding grid means by the [diagonal grid lemma](bichromatic-half-bound-mod16.md). After translation all four sets have mean zero. Put
$$
 P(x,y)=\prod_{d\in D}(y-x-d)\prod_{s\in S}(y+x-s),\qquad
 p_r(Z)=\sum_{z\in Z}z^r.
$$
For $Z=X,Y$, let $L_Z$ extract the coefficient of degree $g$ in the interpolation polynomial on $Z$. Its values on the monomials of degrees $g+i$ are the complete homogeneous symmetric functions $h_i(Z)$, with $h_i=0$ for $i<0$. This follows by reducing powers modulo $\prod_{z\in Z}(T-z)$, or by expanding $\sum_{i\ge0}h_i(Z)w^i=\prod_{z\in Z}(1-zw)^{-1}$.

For odd $r$ from 3 through $g$, assume inductively that every lower odd power sum of all four sets vanishes. Write $c_j=[z^j](1-z^2)^g$, $N=2g-r$, and
$$
 f_j=[z^j](1-z)^{g-r}(1+z)^g.
$$
For $0\le a\le r$ and $j=g-a$, apply $L_XL_Y$ to $x^ay^{r-a}P$. The result vanishes on account of the covering. Multiplying by $r$ gives
$$
 c_{j+r}p_r(X)+c_jp_r(Y)-f_j\big(p_r(D)+(-1)^jp_r(S)\big)=0. \tag{1}
$$
Indeed all terms have total weight $r$ in the four sets of roots, where $p_i$ has weight $i$. Every such product must include an odd power sum, so only a single $p_r$ can contribute. In $h_r$ its coefficient is $1/r$. In the coefficients of the monic label polynomials it is $-1/r$, as follows by expanding $\prod(1-zw)=\exp(-\sum_{i\ge1}p_i w^i/i)$. For the contribution from $D$ this leaves $(y-x)^{g-r}(y+x)^g$ and extraction of its coefficient with $x$-exponent $j$. For $S$ one replaces $x$ by $-x$.

We show that on the odd indices $j=g,g-2,\ldots,g-r+1$, the vector $(f_j)$ is independent of $(v_j)$, where $v_j=c_{j+r}$. All these $v_j$ are nonzero. Logarithmic differentiation of the generating polynomial for $f_j$ gives
$$
 r f_j=(j+1)f_{j+1}+(N-j+1)f_{j-1}.
$$
In particular two consecutive indices of this list cannot both have $f_j=0$. Their intervening coefficient would vanish too, and the recurrence would propagate the zeros back to $f_0=1$. For $r=3$, writing $g=2s+1$, direct binomial expansion gives
$$
 \frac{f_g}{f_{g-2}}=-\frac{2s-3}{2s+1},\qquad
 \frac{v_g}{v_{g-2}}=-\frac{s}{s+2},
$$
which differ for every $s\ge1$. For $r\ge5$ choose an interior index on the list. Applying the recurrence twice gives
$$
 r^2 f_j=(j+1)(j+2)f_{j+2}
 +\big((j+1)(N-j)+j(N-j+1)\big)f_j
 +(N-j+1)(N-j+2)f_{j-2}.
$$
If $f$ were proportional to $v$ on the list, the proportionality constant would be nonzero. Substituting $v_{j+2}/v_j=-(N-j)/(j+r+2)$ and $v_{j-2}/v_j=-(j+r)/(N-j+2)$ would then give
$$
 r^2=r\left(\frac{(j+1)(N-j)}{j+r+2}-(N-j+1)\right)<0.
$$
This proves the independence.

At odd $j$, $c_j=0$, so (1) gives $p_r(X)=0$ and $p_r(D)=p_r(S)$. Under $j\mapsto N-j$ the odd indices on this list become the even indices in (1), $f_{N-j}=f_j$ since $g-r$ is even, and $c_{N-j}=-c_{j+r}$ since $g$ is odd. Thus the same independence gives $p_r(Y)=0$ and $p_r(D)=-p_r(S)$. Induction proves that the odd power sums through $g$ vanish. By Newton's identities the monic polynomials for $X,Y$ are even and those for $D,S$ are odd. In particular all four sets are invariant under negation.

To see that $D=S$, reflect $x$ to $-x$. The same grid is covered with the label sets interchanged. Inductively compare their power sums at each even $r=2,4,\ldots,g-1$. In the difference between $L_XL_Y(x^a y^{r-a}P)$ for the original and interchanged labels, all terms involving lower label moments cancel. After multiplication by $r$ this leaves
$$
 (1-(-1)^j)f_j\big(p_r(D)-p_r(S)\big)=0,\qquad j=g-a,\quad 0\le a\le r.
$$
Some odd index in that interval has $f_j\ne0$ by the recurrence argument for two indices two apart, which applies also for even $r>0$. This gives equality of all power sums through $g$, hence of the sets by Newton's identities.

Finally the spans of $X$ and $Y$ coincide. Otherwise the two opposite sides separated by the larger span would require $2(g+1)$ distinct lines, exceeding the $2g$ available. Both axes have extrema $\pm A$ for the same $A$. The $4g$ boundary targets require every line to hit two targets. For $x\in X$ with $|x|<A$, the line covering $(x,A)$ meets a vertical side at height $x$ or $-x$. That height belongs to $Y$, and $Y=-Y$, so $x\in Y$. The extrema also belong to both axes. This proves $X=Y$. $\square$

## Completing the second residue grid

For each row parity $j$, the balanced-colour reduction gives $g=2l-1$ difference labels and $g$ sum labels in a common residue modulo four. This pool covers two grids. The first has size $(g+1)\times(g+1)$, the second $(g+1)\times g$. Their column sets partition $C_H$, and their row sets partition $R_j$. Applying the lemma to the first grid and using its known column mean $t$, translate by $(t,b_j)$ so its two axes agree and are invariant under negation. The translated label sets are identical and invariant under negation. They contain zero since $g$ is odd, so $b_j$ is an integer. Its parity is $j$, since the common centred axis consists of even coordinates.

Let $U,V$ be the translated column and row sets of the second grid. Since coverage by the common symmetric label set is invariant under independent sign changes, the same labels cover $(U\cup(-U))\times(V\cup(-V))$. The diagonal grid bound and $|U|=g+1$, $|V|=g$ imply both unions have size at most $g+1$. Thus $U=-U$. At $y=0$ the available labels could cover only $g$ column coordinates, so $0\notin V$. Therefore $V\cup(-V)$ has even size and equals $g+1$ in cardinality. Both completed axes have mean zero. Applying the lemma again gives $U=V\cup(-V)$, so the actual rows omit just one element of $U$.

For both parity classes we have therefore obtained $K=C_H-t=-K$ and $R_j=b_j+(K\setminus\{h_j\})$ for some $h_j\in K$. The two centred column sets each have even cardinality and are invariant under negation, so neither contains zero. All elements of $K$ are even and have absolute value less than $2m$ since $K$ and its negative fit in a board of width $4m-1$.

The balanced-colour reduction gives equal row variances for $R_0$ and $R_1$. For either set, $m$ times the sum of squares about its mean is $m\sum_{u\in K}u^2-(m+1)h_j^2$, so $|h_0|=|h_1|$. The row-sum identity $\sum R_0+\sum R_1=m(4m-1)$ gives
$$
 h_0+h_1=m(b_0+b_1-(4m-1)).
$$
If $h_0=h_1$, the odd integer $m$ divides the nonzero even integer $h_0$ of absolute value less than $2m$, an impossibility. Thus $h_1=-h_0$ and $b_0+b_1=4m-1$, proving the theorem.
