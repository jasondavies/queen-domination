# First moments in the four equal parity grids

Suppose $2m$ queens of both colours dominate $Q_{4m}$, where $m$ is even. The [unequal-grid exclusion](bichromatic-eight-unequal.md) leaves $m$ empty rows and columns of each parity, with every occupied line used once. Work first in coordinates about the board midpoint, retaining the original indices for the parity classes.

Let $A$ be the sum of the empty column coordinates measured from the board midpoint, and let $a$ be the sum over even indices minus the sum over odd indices in these coordinates. Define $B,b$ in the same way for the empty rows. Let $p$ be the difference of the sums of the column coordinates of the two queen colours, even colour minus odd, and define $q$ likewise for rows. Then
$$
 bp=2aB,\qquad aq=2bA,\qquad pq=4AB.                                      \tag{1}
$$
If $ab\ne0$, a further identity is
$$
 AB(a^2-b^2)=0.                                                            \tag{2}
$$
In particular either the empty lines have the board midpoint as their mean on one axis, or their two parity means are separated by the same distance on both axes.

**Proof.** The four empty-coordinate sums are $(A\pm a)/2,(B\pm b)/2$, and the corresponding sums of queen coordinates by colour are $(-A\pm p)/2,(-B\pm q)/2$. For each colour apply the [even-square mixed moment](bichromatic-balanced-colours.md) to each of its two grids. Subtracting the two expressions for its covariance numerator, then adding and subtracting the resulting colour equations, yields the first two identities in (1). The sum of the two colours' identities, using the average of the two grid expressions in each colour, and the same mixed moment identity on the full grid yields $m(pq-4AB)=0$.

For (2), re-centre both axes at their respective full empty-coordinate means and scale all coordinates by $2/a$. The two column parity sums are then $1,-1$, and the row sums $t,-t$, where $t=b/a$. In these coordinates the two queen colours have column and row sums $(u,-tu)$ and $(v,tv)$ by (1), with
$$u=\frac2a(-A+B/t),\qquad v=\frac2a(-A-B/t).$$
For each of the four grids $i,j\in\{0,1\}$ put $P_{ij}=\prod(y-x-d)\prod(y+x-s)$ over the $m$ occurrences of each family of its colour. Denote by $E_{ij,0},E_{ij,1}$ the product interpolation functionals applied to $yP_{ij},xP_{ij}$ respectively, divided by $(-1)^{m/2}\binom m{m/2}$. They all vanish. The following linear combination eliminates all third moments:
$$
K_0=E_{11,0}-E_{00,0}+E_{01,0}-E_{10,0},\qquad
K_1=E_{11,1}-E_{00,1}-E_{01,1}+E_{10,1}.
$$
After substituting the two difference-label second moments from the weight-two identities on grids $00,01$, direct expansion gives
$$K_1-tK_0=2t(t-1)(t+1)(u-v)(u+v).$$
One can verify the expansion by taking a complete homogeneous symmetric polynomial on each axis and the corresponding elementary symmetric polynomial with alternating signs on each label family, as in the [odd-half coefficient formula](bichromatic-odd-half-frames.md). The [symbolic checker](../code/frame/check_eight_grid_means.py) uses that formula over the rational function field in $m/2$. Since $u-v=4B/(at)$ and $u+v=-4A/a$, the vanishing gives (2).

## Equal variances and the board midpoint

**Proposition.** Suppose $ab\ne0$ and the four parity sets of empty coordinates have equal variances. Assume either $|a|=|b|$ or no colour has the same coordinate sum as an empty parity set on either axis. Then the mean of every colour's column coordinates, every colour's row coordinates, all empty columns, and all empty rows is the board midpoint. In particular this holds at $n=8h$ for odd $h\ge3$.

For the last implication, [all four coordinate residue classes on each axis have $h$ empty indices](bichromatic-eight-balanced.md). The two empty parity sums differ by $2$ modulo four since $h$ is odd. Every colour has an odd coordinate sum on each axis (there are $h$ odd coordinates), while all empty parity sums are even. The [even-square variance lemma](bichromatic-even-square-variance.md) thus equates the two variances on each of the four grids.

Keep the scaled coordinates and the notation $t,u,v$ above. Equal variances say that the raw square sums on the two column groups are $P,P$ and those on the row groups are $P+(t^2-1)/m,P+(t^2-1)/m$. We use the all-four-variance hypothesis also in the following accounting for exceptions. If $t^2\ne1$ then (2) gives $u=\pm v$. Transposing if needed puts the vanishing board-centred sum on the column axis, so $v=-u$. In that case the weight-three equations determine the difference of the two sum-label second moments, and the weight-four equations imply
$$t u(t^2-1)(u^2-1)=0.$$
For the applications at odd $h$, $|u|=1$ is impossible as it would identify a true queen coordinate sum with an empty parity sum. This proves the reduction under the stated hypotheses.

Here are details of the two coefficient eliminations used below. Write $h=m/2$ and list the eight power sums in the order $X_0,X_1,Y_0,Y_1,D_0,S_0,D_1,S_1$, where diagonal subscripts denote colour. The weights two, three and four use respectively the product interpolation functionals on $P_{ij}$, on $yP_{ij},xP_{ij}$, and on $y^2P_{ij},xyP_{ij},x^2P_{ij}$. Use the same equations on the full grid (unions of the two colours and of the two axis groups). In the $v=-u$ branch put $S=p_2(S_1)$. The weight-two equations on $00,01$ give both difference second moments, and the cubic contrast gives $p_2(S_0)=S-4t u^2+4t-2t/h$. The difference of the first quartic equations on $10,01$, reduced by the cubic equations on $00,01,10$, is $-2tu(t^2-1)(u^2-1)/h$ with the same binomial normalization as above. The [cubic and quartic checker](../code/frame/check_eight_grid_means.py) performs these operations directly.

We are left with $t^2=1$ or $u=v=0$ in the nonexceptional case. For $t=-1$ reverse the ordinate about the board midpoint, keeping the original parity names for each coordinate group, so that $t=1$ in the formulas. Reversing an axis interchanges and negates the label families as appropriate. The four-grid means and mixed-moment equations apply in the new coordinates.

The weight-three equations on $00,01,10$ and the full grid form an eight-by-eight system in the third moments. Its determinant with the stated normalizations is
$$\frac{4h^{10}}{729(h+1)^4(2h-1)^4(2h+1)^2(4h-1)^2}.$$
Solving and imposing the two unused cubic equations gives $p_3(X_0)=-p_3(X_1)$ and $p_3(Y_0)=-p_3(Y_1)$ in both cases. Each of the four label third moments equals the cube of the first moment of that family. When $t=1$, the four label sums are $-2u,0,0,2v$. When $u=v=0$ they are all zero, and in this case also $p_2(D_0)=p_2(S_1)$ and $p_2(S_0)=p_2(D_1)$. The [reflection checker](../code/frame/check_eight_grid_reflection.py) verifies these identities over the rational function field in $h$.

## A half-turn and the two corner labels

Adjoin to $D_0$ the negative of its sum and to $S_1$ the negative of its sum. In either case the four augmented label families now have zero first and third moments. The first three power sums of $X_0$ agree with those of $-X_1$, and likewise on the row axis. The covering polynomials enlarged by the two additional factors still vanish on their respective target grids.

Compare the grid $X_0\times Y_j$ with the half-turn of $X_1\times Y_{1-j}$, of the same colour, for each $j=0,1$. We show by induction that this identifies the axes under the half-turn and each augmented label family under negation. For a local grid with $d,s$ augmented labels and a comparison at degree $r$, write
$$
c_i=[z^i](1-z)^d(1+z)^s,\qquad
f_i=[z^i](1-z)^{d-r}(1+z)^s,\qquad
b_i=[z^i](1-z)^d(1+z)^{s-r}.
$$
The coefficient row on the four new moment changes is $(c_{i+r},c_i,-f_i,-b_i)$ by the product interpolation formula. The local range is $m+2-r\le i\le m-1$ since $d+s=2m+1$. At even $r$, label changes vanish. At $i=m-2$ both axis coefficients are nonzero for $4\le r\le m$. They are the same in both colours, since $i,i+r$ are even and the top polynomials are $(1-z^2)^m(1\pm z)$. The two comparisons have opposite row changes and the same column change, so both changes vanish.

At odd $r$, the two common axis unknowns are $p_r(X_0)+p_r(X_1)$ and $p_r(Y_0)+p_r(Y_1)$. There are four label unknowns, each twice its corresponding augmented power sum. At $r=5$ the six local rows have determinant
$$\frac{25h^6(h+1)^4}{8(h+2)^2(2h-3)^4(2h-1)^4(2h+1)^2}.$$
At $r=7$ number the ten local rows from zero with increasing $i$ within each colour, and take rows $0,1,2,4,5,6$. Their determinant is
$$\frac{49h^6(h-1)(h+1)^4(2h-9)}
{4(h+2)(h+3)^2(2h-5)^4(2h-3)^4(2h-1)^3(2h+1)^2}.$$
Here the row normalization uses $(-1)^h\binom{2h+1}{h}$. Both determinants are nonzero whenever the weight is needed and are checked in the same script.

For odd $9\le r\le m$, compare the full grid with its half-turn. Here $d=s=2m+1=g$. The indices $g+2-r\le i\le g-2$ include three successive odd and three successive even indices, at spacing two. On the odd indices only $c_{i+r}$ contributes from the axes. It is independent of $f_i$, by the [two-step recurrence](bichromatic-sharp-squares.md). Reversing the index $i\mapsto2g-r-i$ permutes the displayed interval and gives the corresponding independence of $c_i$ and $f_i$ on its even indices. Thus both full axis changes vanish. They are twice the local axis changes. Returning to each local grid, $f_i,b_i$ are independent on its interval. They obey three-term recurrences of the same degree with distinct middle coefficients $s-d+r$ and $s-d-r$, by logarithmic differentiation. Proportionality would force two consecutive interior coefficients to vanish, contradicting the recurrence and the nonzero constant terms. Thus each individual label change vanishes.

Newton's identities now identify $X_0=-X_1$, $Y_0=-Y_1$ and the unaugmented degree-$m$ label families with their negatives. For the two augmented families of degree $m+1$, the remaining odd power sum at degree $m+1$ also vanishes. The axes and all lower moments are already identified, and the only unknown on each local grid has coefficient from $(1\pm z)^m$, nonzero at $i=m-1$. This establishes the claimed symmetry.

The two centres in physical board coordinates, $t_x,t_y$, are half-integers because each reflection exchanges the two parity sets. Let $b_0=(4m-1)/2$ and $j_x=b_0-t_x$, $j_y=b_0-t_y$, both integers. Treat an ordinate reversal, if used, as a board reflection in these physical coordinates. The sum of all queen coordinates on each axis relative to its empty mean is $4m j_i$. The full relative difference and sum totals are therefore $4m(j_y-j_x)$ and $4m(j_y+j_x)$. In each slope one colour's true labels are already symmetric and the other colour needed only one added root. If a total is nonzero it is itself an actual label, opposite the adjoined root. In either slope the actual labels on the board range over an interval of radius $4m-1$ about $e=j_y\mp j_x$. Hence a nonzero $e$ satisfies $|(4m-1)e|\le4m-1$ and $|e|=1$. The two values $j_y-j_x,j_y+j_x$ have the same parity. If they were nonzero, both would yield an extreme diagonal and force a queen at its unique board corner. A difference-extreme corner and a sum-extreme corner share a row or column, contrary to single occupancy. Hence $j_x=j_y=0$ and both centres are the board midpoint. This also gives $A=B=0$ and $u=v=0$ by (1).

Finally the actual centred difference and sum multisets coincide across the two colours. Reflect an axis of a parity grid about the midpoint. It goes to an opposite-colour grid, and the new labels exchange slopes up to signs. The individual label families are already symmetric. Their first three moments match those of the target grid's families, by the cubic computation at $u=v=0$. For an even $r$ at the first unmatched moment, the fixed grid gives equations $f_i(\Delta D+(-1)^i\Delta S)=0$, with $f_i=[z^i](1-z)^{m-r}(1+z)^m$ and $m+1-r\le i\le m-1$. At $r=4$, the even index $m-2$ has $f_{m-2}/[z^{m-2}](1-z^2)^m=-(m+2)/(4(m-3))\ne0$, and one of the two odd coefficients is nonzero. For even $r\ge6$ there are two indices of each parity and the three-term recurrence excludes simultaneous zeros two indices apart. Thus both changes vanish, giving $D_0=S_1$ and $S_0=D_1$ in board-centred coordinates. At odd $h$, these conclusions apply to every remaining configuration.
