# Square sums in a diagonally covered square

**Lemma.** Let $g\ge5$ be odd, and let $X$ be a set of $g$ real coordinates summing to zero. Suppose that $D,S$ are sets of $g-2,g$ real labels respectively, each summing to zero, and that every $(x,y)\in X\times X$ satisfies $y-x\in D$ or $y+x\in S$. Write $A_2=\sum_{a\in A}a^2$. Then
$$
 S_2=\frac{4}{g+1}X_2+\frac{g}{g-2}D_2. \tag{1}
$$

**Proof.** Let $L$ take the coefficient of degree $g-1$ in the remainder modulo $\prod_{x\in X}(T-x)$. Its values on degrees $g-1,g,g+1$ are $1,0,X_2/2$, since $\sum X=0$. Form the polynomial
$$P(x,y)=\prod_{d\in D}(y-x-d)\prod_{s\in S}(y+x-s).$$
The value of $L_xL_y(x^2P)$ is zero by coverage and interpolation. Each root polynomial has second coefficient zero and third coefficient equal to minus half the square sum of its roots. Put $j=g-3$ and
$$
 c_i=[z^i](1-z)^{g-2}(1+z)^g,\quad f_j=[z^j](1-z)^{g-4}(1+z)^g,\quad b_j=[z^j](1-z^2)^{g-2}.
$$
Multiplying the interpolation identity by two gives
$$
 (c_j+c_{j+2})X_2-f_jD_2-b_jS_2=0.
$$
Indeed the highest homogeneous part of $x^2P$ can contribute only at bidegrees $(g-1,g+1)$ and $(g+1,g-1)$, since $L(T^g)=0$. Its part two degrees lower contributes only at $(g-1,g-1)$.

Write $g=2m+1$, so $b_j=(-1)^{m-1}\binom{2m-1}{m-1}\ne0$. Expanding $(1-z^2)^{2m-1}(1+z)^2$ gives $c_{j+2}=0$ and $c_j/b_j=2/(m+1)$. Expanding $(1-z^2)^{2m-3}(1+z)^4$ gives
$$
\frac{f_j}{b_j}=
\frac{\binom{2m-3}{m-1}-6\binom{2m-3}{m-2}+\binom{2m-3}{m-3}}{\binom{2m-1}{m-1}}
=-\frac{2m+1}{2m-1},
$$
where binomial coefficients with negative lower index are zero. Substitution proves (1). $\square$

## A modulo-nine consequence

Let $k\equiv7\pmod9$ be odd. A bichromatic dominating set of $k$ queens on $Q_{2k}$ with distinct occupied rows and columns cannot have empty column and row sets $C,R$ satisfying $R=2k-2-C$ and $\sum C=k(k-1)$ in the board indices $0,\ldots,2k-1$.

Indeed, write $x=\mathrm{column}-(k-1)$ and $y=(k-1)-\mathrm{row}$. The empty grid becomes $X\times X$, where $X=C-(k-1)$ has sum zero. The occupied coordinates on the two axes complement $X$ in $[1-k,k]$ and $[-k,k-1]$ respectively. Consequently the queen differences total $-2k$ and the queen sums total zero. Retain one copy of each difference that occurs with its negative. All targets whose sum label is absent still have their difference covered, since transposition witnesses its opposite. Difference zero must occur, since otherwise the $k$ targets $(x,x)$ would need $k$ distinct even sum labels. The retained differences thus have odd cardinality at most $k-2$, since the original difference total is nonzero. The perimeter has $4k-4$ targets, with at most two on any diagonal. Hence exactly $k-2$ differences and $k$ distinct sums remain. They give sets $D,S$ satisfying the lemma. The two discarded difference occurrences $u,v$ total $-2k$.

Put $B_2=\sum_{i=1-k}^k i^2$. Summing $(y-x)^2+(y+x)^2=2(x^2+y^2)$ over the queens gives
$$D_2+S_2+u^2+v^2=4(B_2-X_2).$$
Write $k=3t+1$. Equation (1) gives $S_2\equiv-X_2-D_2\pmod3$, hence $u^2+v^2\equiv B_2\pmod3$. In $[-3t,3t+1]$ there are $4t+1$ integers nonzero modulo three. Here $t\equiv2\pmod3$, so $u^2+v^2\equiv0\pmod3$. This requires both $u,v$ to be divisible by three, contrary to $u+v=-2k$.
