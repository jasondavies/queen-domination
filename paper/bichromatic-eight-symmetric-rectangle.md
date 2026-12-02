# Symmetric rectangles on boards of order divisible by eight

**Theorem.** Let $n=8h$, $h\ge3$. Use the board midpoint as origin on both axes. Suppose a half-size bichromatic cover has symmetric empty coordinate sets $X=-X$, $Y=-Y$ of size $4h$ and identical symmetric multisets $L=-L$ of all difference and sum occurrences. Suppose each parity occurs $2h$ times on each empty axis and in each diagonal family. If the four empty parity classes have equal variances and all four of their means are nonzero, then $X=Y$.

This excludes the nonmatching parity means in the [board-midpoint case](bichromatic-eight-means.md). In the notation with column parity sums $\pm1$, row parity sums $\pm t$ after scaling, and queen-colour offsets zero, the only possibilities left by this theorem have $t=\pm1$.

## The remaining endpoint configuration

Write $A=\max X$, $B=\max Y$, and transpose if necessary. At equal spans the boundary argument gives $X=Y$. Briefly, if zero occurs in $L$, symmetry and the perimeter bound require a single duplicate zero and lossless distinct boundary hits. Otherwise the four tangent lines are required at the corners and use all four lost incidences. Either way each interior radius on one axis must occur on the other, giving equality. [Full boundary argument](bichromatic-eight-balanced.md)

Consider $A>B$. Put $\delta=A-B$, $M=A+B$; these are integers of opposite parity. All occurrences must hit the two extreme columns exactly once, so $L=\pm P$ for $2h$ distinct positive labels, $h$ of each parity. The corner requires exactly one of $\delta,M$.

If $M\in P$, delete the two extreme columns. The two lines of label $\pm M$ in each slope hit only the deleted corners. The remaining symmetric rectangle has dimensions $4h$ by $4h-2$, with $4h-2$ common symmetric labels. Write $a$ for the smaller axis's extreme radius. Necessarily $a<B$, since for $a\ge B$ its two extreme columns have $8h$ targets and the $8h-4$ remaining lines can have at most two double hits. Boundary saturation now forces the positive remaining labels to be precisely the odd multiples of $B-a$ through $(4h-3)(B-a)$, by the symmetric-rectangle descent. Both $B,a$ are half-integers, so these $2h-1$ labels have a single parity, whereas after removing $M$ at least $h-1$ labels of each parity remain. [Symmetric-rectangle descent](bichromatic-wide-frames.md)

Hence $\delta\in P$. From $Y=\{\pm(p-A):p\in P\}$ no two members of $P$ sum to $2A$. The row $B$ shows that each of the $4h-2$ interior columns belongs to $\{\pm(p-B):p\in P\}$. If two projected radii coincide or if $\delta-B$ is an interior column, descent on the cells $(\delta-B,p-A)$ contradicts the two equally numerous parities of $P$. This argument uses only $h\ge2$ and the oddness of $2B$. Thus the only unused radius is $|\delta-B|$. [Collision and omission arguments](bichromatic-eight-balanced.md)

Put $Q=(P\setminus\{\delta\})\cup\{M\}$. Then
$$
 X=\{\pm(q-B):q\in Q\},\qquad Y=\{\pm(q-A):q\in Q\}.
$$
The parity group $Q_+$ of $M$ has $h+1$ entries; the other group $Q_-$ has $h-1$. Write $d=M/2$, $c=\delta/2$. The two group means are $d+z,d-z$ for some $z$ with $2z\in\mathbb Z$. Indeed choose the parity class on each axis taking positive signs for $Q_+$ and negative signs for $Q_-$. Within-group variances are identical on both axes. Equality of the two union variances gives $(u+v-2A)^2=(u+v-2B)^2$ for group means $u,v$, so $u+v=M$. Their reduced denominators divide $h+1,h-1$, respectively, and are equal since $u+v$ is integral. For even $h$ these two bounds are coprime. For odd $h$ each bound can first be halved, since summing an even number of integers of like parity gives an even numerator. The resulting bounds are consecutive. Thus $u,v$ are integers.

## Local and full grid moments

For $q\in Q$ put $r=q-d$ and give it sign $\epsilon=1$ on $Q_+$, $-1$ on $Q_-$. The two selected axis classes and their label pools are
$$
\begin{aligned}
 X_0&=\{\epsilon(r+c)\},&Y_0&=\{\epsilon(r-c)\},\\
 D_0&=\{\pm(r+d):q\in Q_-\}\cup\{\pm2c\},&
 S_0&=\{\pm(r+d):q\in Q_+\setminus\{M\}\}.
\end{aligned}
$$
Indeed a cell using the same $q$ on both axes has difference of parity $\delta$ and sum of parity $M$. Since each axis class has a single board parity, this determines its pools everywhere. The full grid has axes $\pm X_0$, $\pm Y_0$ and both its label pools are $D_0\cup S_0$.

Write $U_j=\sum r^j$, $V_j=\sum\epsilon r^j$. We have $U_0=2h$, $V_0=2$, $U_1=2z$, $V_1=2hz$. The selected axis sums are $2hz+2c,2hz-2c$, so $hz\ne\pm c$ by hypothesis. Apply the [square-grid interpolation equations](bichromatic-centred-even-square.md) to the local grid of side $2h$ and the full grid of side $4h$. At weight $w$ use offsets $1-w,\ldots,-1$ in this order, first on the local grid, then on the full grid. The [exact checker](../code/frame/check_eight_symmetric_rectangle.py) uses the binomial theorem on the displayed sets to generate all power sums. At weight two eliminate $V_2$; at weight three eliminate $V_3,U_2$; at weight four eliminate $V_4,U_4,U_3$; at weight five eliminate $V_5$. In each step use the first equation with a nonzero linear coefficient. The only geometric factors in the pivots are $c,d$, both positive.

In units with $c=1$, the numerator polynomials of two unused weight-five equations have the same leading term in $z$, which cancels on subtraction. Their difference factors into a nonzero factor depending only on $h$, the factors $d$ and $(hz)^2-1$, and a quadratic in $z$. Here $d>0$ and $hz\ne\pm1$ in these units. Thus the quadratic vanishes. Restoring $c$ gives
$$
 (3h-2)(d^2-4c^2)+2dz=h(6h-1)(2h+1)z^2.                         \tag{1}
$$
If $z=0$, (1) gives $d=2c$ and hence $A=3B$. This violates $B\ge2h-1/2$ and $A\le4h-1/2$. Assume $z\ne0$.

There is a second constraint from the board itself. Each occupied row and column contains precisely one queen. Summing $(y-x)^2+(y+x)^2=2(x^2+y^2)$ over those queens gives
$$
 3U_2+4dz+(2h-4)d^2+(4h+4)c^2=\frac{8h((8h)^2-1)}{12}.
$$
Here the sum of squares over the two empty axes is $4U_2+8hc^2$; the square sum over one full label family is $2U_2+8dz+(4h-8)d^2+8c^2$. Substitute the value of $U_2$ found at weight three to obtain
$$
 Fc^2+Gd^2+Hz^2-Idz=128h^4-2h^2,                                \tag{2}
$$
where
$$
\begin{aligned}
 F&=12h^2+48h-36, &G&=12h^2-12h+12,\\
 H&=48h^4-24h^3+24h^2-12h, &I&=24h^3-12h^2+12.
\end{aligned}
$$
Completing the square in $d$ bounds $z^2$ strictly below $25/4$. Indeed $25(4HG-I^2)-16G(128h^4-2h^2)$ has strictly positive coefficients in $h-3$. Consequently $|z|$ is one of $1/2,1,3/2,2$.

## Four modular obstructions

Use units of $z$, writing $v=d/z$, $w=c/z$. Equation (1) determines
$$ w^2=\frac{(3h-2)v^2+2v-h(6h-1)(2h+1)}{4(3h-2)}. $$
Reduce the third unused weight-five equation by this identity. After removal of nonzero factors depending only on $h$, it is $(v-2h-1)C(h,v)=0$ for a cubic $C$ in $v$. The factor $v=2h+1$ would give $w^2=0$, impossible. The checker constructs $C$ directly from that equation and verifies the factorization.

Substituting the same $w^2$ in (2) gives the quadratic numerator $E$ of $z^2(Fw^2+Gv^2+H-Iv)-(128h^4-2h^2)$. A common root of $C,E$ forces their resultant in $v$ to vanish. For each allowed magnitude, the resultant is a nonzero rational constant times $h^3(3h-2)^2$ times a primitive integer polynomial $P_z(h)$ of degree 24. In each case the indicated prime has the property that $P_z(h)$ is nonzero at every residue, contradicting integral $h$.

| Magnitude of $z$ | $1/2$ | $1$ | $3/2$ | $2$ |
|---|---:|---:|---:|---:|
| Prime | 11 | 17 | 17 | 23 |

The checker performs all eliminations, verifies the factorizations over the rationals, and evaluates each primitive polynomial at every residue modulo its prime. [Symbolic and modular verification](../code/frame/check_eight_symmetric_rectangle.py)
