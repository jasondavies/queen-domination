# Polynomial and difference-set restrictions on a half-size queen cover

Let $k\ge2$. Place $k$ dominating queens on the integer board $[0,2k-1]^2$.
Write $X,Y$ for the sets of empty columns and rows, $T,S$ for the sets of occupied
difference and sum diagonals (labels $y-x$ and $y+x$), and $d_R,d_C,d_T,d_S$ for the
shortfalls from $k$ in each occupied line count. Then
$|X|=k+d_C$ and $|Y|=k+d_R$. These results apply to both queen colours together.

## Interpolation on the empty grid

Howe, Huffman, Kohlmeyer and Kruer apply the grid coefficient functional
to the full board in their proof of the even-$k$ mixed coordinate identity.
Here the grid consists of the empty rows and columns, so the degree depends
on the number of distinct occupied diagonals. [Howe et al., §4](https://hexagonmath.org/pdf/2611.00974v1#page=4)

The polynomial
$$P(x,y)=\prod_{t\in T}(y-x-t)\prod_{s\in S}(y+x-s)$$
vanishes on $X\times Y$. For any finite set $Z$ of distinct integers put
$$L_Z(f)=\sum_{z\in Z}\frac{f(z)}{\prod_{z'\in Z\setminus\{z\}}(z-z')}.$$
This is the leading coefficient of the remainder of $f$ modulo
$\prod_{z\in Z}(u-z)$. For $j<|Z|-1$ it annihilates $u^j$, and at
$j=|Z|-1,|Z|$ it gives $1,\sum Z$ respectively. Thus $L_XL_Y(P)=0$.

Write $\alpha=|X|-1$, $\beta=|Y|-1$, and $P_j$ for the homogeneous part
of degree $j$. With total deficit two, $\deg P=\alpha+\beta$, so
$$[x^\alpha y^\beta](y-x)^{k-d_T}(y+x)^{k-d_S}=0.$$
The binomial expansion gives the following impossible profiles, with tuple order
$(d_R,d_C,d_T,d_S)$.

| Parity of $k$ | Profiles excluded |
| --- | --- |
| Odd | $(0,2,0,0)$, $(2,0,0,0)$, $(0,0,1,1)$ |
| Even | $(1,1,0,0)$, $(0,0,2,0)$, $(0,0,0,2)$ |

For the first two odd cases and the first even case the top polynomial is
$(y^2-x^2)^k$, and both target exponents are even. For $(0,0,1,1)$ it is
$(y^2-x^2)^{k-1}$. For $(0,0,2,0)$ or $(0,0,0,2)$ with $k$ even,
only the mixed term of $(y\pm x)^2$ contributes to
$[x^{k-1}y^{k-1}](y^2-x^2)^{k-2}(y\pm x)^2$, with nonzero coefficient.

With total deficit one, let $D=\deg P=\alpha+\beta+1$ and put $X_1=\sum X$,
$Y_1=\sum Y$, $T_1=\sum T$, $S_1=\sum S$. The three surviving terms give
$$
0 = [x^\alpha y^\beta]P_{D-1}
+ X_1 [x^{\alpha+1}y^\beta]P_D
+ Y_1 [x^\alpha y^{\beta+1}]P_D .
$$
The following table gives the expression after dividing by a nonzero binomial
coefficient. Transposition and reflection give the other two single deficits.

| Sole deficit | $k$ odd | $k$ even |
| --- | --- | --- |
| $d_C=1$ | $X_1-\frac{k+1}{2k}(S_1-T_1)$ | $Y_1-\frac12(S_1+T_1)$ |
| $d_T=1$ | $X_1+Y_1-S_1$ | $X_1-Y_1+\frac{k}{k-1}T_1$ |

For the first row use $P_D=(y^2-x^2)^k$ and
$P_{D-1}=((S_1-T_1)x-(S_1+T_1)y)(y^2-x^2)^{k-1}$.
For the second row use $P_D=(y^2-x^2)^{k-1}(y+x)$ and
$P_{D-1}=-T_1(y^2-x^2)^{k-2}(y+x)^2-S_1(y^2-x^2)^{k-1}$.

Write $A=\sum_{q}x_q$, $B=\sum_{q}y_q$, $H=k(2k-1)$.

* A sole column deficit is **impossible for odd $k$**. If $u$ is the
  twice-occupied column then $X_1=H-A+u$ and $S_1-T_1=2A$, giving
  $(2k+1)A=k(H+u)$. Modulo $2k+1$, $H\equiv1$ and $k$ is invertible,
  whereas $0\le u\le2k-1$. For even $k$ the same deficit requires
  $Y_1=B=H/2$. Transpose to obtain the row statement.
* With a sole difference-diagonal deficit, odd $k$ requires $A+B=H$.
  For even $k$ let $u$ be the repeated difference label. Then
  $(2k-1)(B-A)=ku$. The only feasible multiple of $2k-1$ for the repeated
  label is zero, since both endpoints label single-square diagonals. Hence
  $u=0$ and $A=B$. Reflecting one board coordinate gives the sum-diagonal
  statements: for odd $k$, $A=B$; for even $k$, the repeated label is $2k-1$.

The [frame side identity](queen-domination.tex) forces $d_R=d_T=d_S=0$
when the frame is wider than tall, and $d_C\le2$. Consequently for **every
odd $k$, a nonsquare frame forces all four deficits to vanish**.

## A graph on the empty columns

Join two distinct empty columns $a,b\in X$ when $|b-a|\notin Y-Y$. No diagonal
through a target on one of them can reach a target on the other. Their
$2|Y|$ targets therefore require at least $2(k+d_R)$ distinct diagonals.
Only $2k-d_T-d_S$ are available. An edge thus forces $d_R=d_T=d_S=0$.
Every target in those two columns receives exactly one occupied diagonal.

Label each nonisolated vertex by the set of occupied diagonals covering
its targets. Each label has size $k$ and adjacent labels are complementary.
Suppose two columns at distance $u>0$ have the same label. At the first
column split $Y=A_+\sqcup A_-$ according to the two slopes. At the second,
$Y=(A_++u)\sqcup(A_--u)$. For $A(z)=\sum_{j\in A_+}z^j$ and
$B(z)=\sum_{j\in A_-}z^j$ this gives
$$(z^u-1)(z^u A(z)-B(z))=0.$$
Consequently $A_-=A_++u$ and $k$ is even. A label cannot occur at three
columns, since the two positive distances from the leftmost one would give
two different translates equal to the same nonempty finite set.

For odd $k$ the graph is a matching together with isolated vertices.
For even $k$ every nontrivial component is bipartite with at most two
vertices in each part, since paths carry alternating complementary labels.
The same conclusions hold with rows and columns exchanged.

For example, write $w=\max X-\min X$, $h=\max Y-\min Y$ and suppose $w>h$.
Each empty column to the left of $\max X-h$ is adjacent to $\max X$,
and each one to the right of $\min X+h$ is adjacent to $\min X$. These
outer strips therefore contain at most one empty column each for odd $k$
and at most two each for even $k$. If $|X|$ exceeds the sum of these two
bounds, the central interval $[\max X-h,\min X+h]$ must be nonempty and
$$
w\le 2h-|X|+3\quad(k\text{ odd}),\qquad
w\le 2h-|X|+5\quad(k\text{ even}).
$$

The [checker](../code/frame/check_even_frame_interpolation.py) tests the divided
differences directly on arbitrary inputs, checks archived half-size covers
under their board symmetries, and counts excluded canonical roots for a
specified even order. These restrictions leave the general bichromatic
existence question open.

## A restriction on the distance between empty columns

Let $a<b$ be adjacent vertices of the graph above, $w=b-a$, and let $j$ be
the number of targets in column $a$ covered by a difference diagonal. The
remaining $k-j$ difference diagonals hit column $b$. Each of the $k$ empty
rows occurs once on each column. On a target $(c,r)$ its diagonal label is
$r-c$ for a difference and $r+c$ for a sum. Adding the labels of all $2k$
targets therefore gives
$$
  2\sum_q y_q=2\sum_{r\in Y}r+w(2j-k).
$$
The left side counts each queen's two diagonal labels once. The queens
occupy distinct rows, so $\sum_{r\in Y}r=k(2k-1)-\sum_q y_q$. Hence
$$
  w(2j-k)=4\sum_q y_q-2k(2k-1).
$$
If $k$ is odd, the right side is $2$ modulo $4$, and $2j-k$ is odd.
Consequently **every edge has length $2$ modulo $4$**. In particular a
nonsquare frame on a board of order $4m+2$ has longer span $2$ modulo $4$.
Here span means the difference of the extreme indices. The two extreme
empty columns are adjacent whenever their span exceeds the empty-row span.

## An identity for odd half-size

Center both axes at the board midpoint. Write $A=\sum_i u_i$, $B=\sum_i v_i$,
$C=\sum_i u_i^2$ and $D=\sum_i v_i^2$, counting each queen $(u_i,v_i)$ once.
For **every odd $k\ge3$**, domination of $Q_{2k}$ by $k$ queens implies
$$
    k(C-D)=(4k+3)(A^2-B^2).
$$
The coordinates may all be doubled to use integers. No hypothesis on
repeated rows, columns or diagonals is needed.

Use the full-board coefficient functional of Howe et al. Let $Z$ be the
$2k$ centered coordinates, $H=\sum_{z\in Z}z^2$, and put
$U(x)=\prod_i(x-u_i)$, $V(y)=\prod_i(y-v_i)$ and
$P=\prod_i((y-v_i)^2-(x-u_i)^2)$. Domination implies $U V P=0$ on
$Z^2$. The functional $f\mapsto L_Z(Uf)$ annihilates every monomial of
degree below $k-1$. On monomials of degrees $k-1,k,k+1$ its values are
$1,-A,(H+A^2-C)/2$, respectively. These follow by multiplying by $U$
and reducing powers modulo the board polynomial. For $L_Z(Vf)$ substitute
$B,D$ for $A,C$.

Set $L=y^2-x^2$, $J=\sum_i u_i v_i$, $r=(k-1)/2$ and
$f=(-1)^r\binom{2r}{r}$. Only the three highest homogeneous parts of $P$
contribute. In descending order these are
$$
 L^k,\qquad 2(Ax-By)L^{k-1},\qquad
 (D-C)L^{k-1}+
 [2(A^2-C)x^2-4(AB-J)xy+2(B^2-D)y^2]L^{k-2}.
$$
After division by $f$, their contributions are
$k(B^2-A^2+C-D)/(k+1)$, $2(B^2-A^2)$ and $B^2-A^2$.
Their sum vanishes, giving the identity.
