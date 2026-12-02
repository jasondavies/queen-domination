# A variance identity for diagonally covered even squares

**Lemma.** Suppose $g\ge4$ is even and the grid $X\times Y$, with $g$ distinct coordinates on each axis, is covered by $g$ difference and $g$ sum occurrences. Take the respective means of $X,Y$ as origins. Let $u,v$ be the coordinate sums of the $g$ queens in these translated axes. For arbitrary multisets of labels $D,S$ these sums are $u=(\sum S-\sum D)/2$, $v=(\sum S+\sum D)/2$. Then
$$uv\left(\sum_{x\in X}x^2-\sum_{y\in Y}y^2\right)=0.$$

**Proof.** Put $P(x,y)=F(y-x)G(y+x)$ for the monic root polynomials of the two label lists, and denote the coefficients two places below their leading terms by $d_2,s_2$. Let $L_X,L_Y$ take the coefficient of degree $g-1$ after division with remainder by the respective grid polynomials. On degrees $g-1,g,g+1$ the values for $X$ are $1,0,X_2/2$ with $X_2=\sum x^2$, and likewise for $Y$.

Since $P$ vanishes on the grid, $L_XL_YP=0$. The leading part $(y^2-x^2)^g$ contributes zero, since the grid means are zero and $g-1,g+1$ are odd. The degree-$2g-1$ part is killed by the zero means. In degree $2g-2$ the product of the two first root coefficients also contributes zero, since $(y^2-x^2)^{g-1}$ contains no odd powers. The coefficients multiplying $d_2,s_2$ are opposites. The one for $d_2$ is $[z^{g-1}](1-z^2)^{g-2}(1+z)^2=2(-1)^{g/2-1}\binom{g-2}{g/2-1}\ne0$. Hence $d_2=s_2$.

Adjoin a virtual queen at $(-u,-v)$, so that each enlarged root list sums to zero. Its new second coefficients satisfy
$$d_2^+-s_2^+=d_2-s_2-(v-u)^2+(v+u)^2=4uv.$$
The enlarged polynomial still vanishes on the original grid. Apply $L_XL_Y$ to it. The maximum degree now exceeds $2g-2$ by four. With the two label sums and the two grid means zero, only a single fourth-degree contribution or two second-degree contributions are possible. The leading form $(y^2-x^2)^{g+1}$ contributes zero, since exponents $g-1,g+1,g+3$ are odd. The two fourth root coefficients also give zero. For example the coefficient for the difference list is $[z^{g-1}](1-z^2)^{g-3}(1+z)^4=0$, by equality of the middle binomial coefficients of odd order $g-3$. The product of the two second root coefficients gives zero by parity.

For a second root coefficient paired with a second axis moment, let $B=(-1)^{g/2}\binom{g}{g/2}$. The coefficients of $(1-z^2)^{g-1}(1+z)^2$ at $g-1,g+1$ are $-B,B$, respectively. Reflection in $z$ reverses both signs for the sum list. The remaining interpolation identity is therefore
$$0=\frac{B}{2}(X_2-Y_2)(d_2^+-s_2^+).$$
This proves the lemma. $\square$

## Equal parity-class means on both axes

Suppose $n=8h$ in the [equal-grid case](bichromatic-eight-balanced.md), and the even and odd empty coordinate sets have the same mean on each axis. Use these common means as axis origins. It is impossible for both colours to have nonzero coordinate sums on both axes.

Indeed let $g=2h$ and write $C_0,C_1,R_0,R_1$ for the two parity classes on each axis. Both colours have $g$ queens. If both products of coordinate sums are nonzero, the lemma on the four grids $C_i\times R_j$ says that all four square sums coincide. We show that $C_0=C_1$ and $R_0=R_1$ in their respective centred axes, contradicting disjointness.

For any $3\le r\le g$ suppose the two column sets and the two row sets respectively agree in all power sums below $r$. Write $U,V$ for the column and row power-sum differences at $r$, subtracting class one from class zero. The same colour covers $C_0\times R_j$ and $C_1\times R_{1-j}$ with identical diagonal lists. Comparing the product interpolation identities for its diagonal polynomial multiplied by the monomials of degree $r-2$ gives
$$c_{a+r}U+(-1)^j c_aV=0,\qquad g+1-r\le a\le g-1,\qquad c_i=[z^i](1-z^2)^g.$$
All lower-moment contributions cancel. The coefficient of the new power sum in the complete homogeneous symmetric polynomial of degree $r$ is $1/r$ on either axis. Thus these equations require no new label moments. For odd $r$, take $a=g-1,g-2$ in turn to obtain $U=V=0$. For even $r$, take $a=g-2$ in both colours' equations; both coefficients are nonzero and the two signs give the same conclusion. Newton's identities now identify the two pairs of sets.

The two colours also cannot both have zero coordinate sum on the same axis. Suppose their column sums are zero. The common column mean is then the board midpoint: it is the mean of the empty columns and also of the singly occupied columns. We prove that each column parity set is symmetric about this midpoint, contradicting the fact that reflection in the half-integral midpoint interchanges parities.

Reflect a grid about its centred column axis. The two label families of its colour are exchanged and the rows stay fixed. The label first moments agree because $u=0$. The second moments agree by $d_2=s_2$ in the lemma's proof. In each comparison all column moments of degrees one and two also agree. If the moments agree below degree $r$, put $A=p_r(C_i)-p_r(-C_i)$ and $T=p_r(D)-p_r(S)$ for the colour in question. The same interpolation comparison now gives
$$c_{a+r}A=(1-(-1)^a)f_aT,\qquad g+1-r\le a\le g-1,\qquad f_a=[z^a](1-z)^{g-r}(1+z)^g.$$
At $r=3$ choose $a=g-1$. Reversal gives $f_{g-1}=-f_{g-2}$ and $c_{g+2}=c_{g-2}$. Binomial expansion yields $f_{g-2}/c_{g-2}=-(g+2)/(4(g-1))$. Each column class is used by both colours, so the column changes coincide and the two colour changes coincide. The union grid has twice each change but a different coefficient ratio at $2g$. Thus all third moments agree in these comparisons.

At even $4\le r\le g$ we have $A=0$. Some available odd $a$ has $f_a\ne0$, since the interval includes two odd indices two places apart and the [three-term coefficient recurrence](bichromatic-sharp-squares.md) excludes zeros at both. Thus $T=0$. At $r=5\le g$, reversing the two odd indices gives even indices $g-2,g-4$. Put $q=g/2$. The difference between the ratios $f_a/c_a$ at these even indices is
$$\frac{5(q+1)(2q+1)}{4(q-1)(2q-3)(2q-1)}\ne0.$$
Reversal preserves $c_{2g-a}=c_a$ and sends $f_a$ to $-f_{2g-r-a}$ for odd $r$. Consequently the two equations are independent. For odd $r\ge7$ the interval has at least three odd indices spaced two apart. The [twice-iterated recurrence](bichromatic-sharp-squares.md) excludes proportionality of $f_a$ and $c_{a+r}$ there. Hence $A=T=0$ at all the remaining odd degrees as well. Newton's identities give the asserted column symmetry, a contradiction. The same holds with rows and columns exchanged.

Finally the [even-square covariance identity](bichromatic-balanced-colours.md) at these origins gives $J_j=u_jv_j$ for each colour, where $J_j$ is the sum of products of the queen coordinates. Applying the same identity to the full grid gives $J_0+J_1=(u_0+u_1)(v_0+v_1)$. Thus $u_0v_1+u_1v_0=0$. Together the exclusions imply that one colour has both coordinate sums zero and the other has both nonzero. The lemma then equates the coordinate variances on each parity grid served by the latter colour.

For even $h$ the remaining case has exactly $h$ labels of each residue modulo four in each diagonal family and exactly $h$ empty coordinates of each residue on each axis. To see this, orient the [residue classification](bichromatic-eight-balanced.md) with uniform row counts. Equal parity-class sums on the column axis exclude a single deviation of size one, since those two sums would differ by two modulo four. The wide-rectangle argument excludes deviation two. If both column deviations had size one, the even empty columns would have square sum $4$ modulo eight, while the even empty rows would have square sum zero. The odd columns and odd rows both have square sum $m=2h$ modulo eight. Equality of the two non-centred colour grids' variances implies that the difference of the even and odd raw column square sums is equal up to sign to its row counterpart: the common means on each axis cancel. Thus $4-m\equiv\pm m\pmod8$, impossible since $4\mid m$.

With uniform coordinate counts, each parity-class coordinate sum is zero modulo four. The centred colour has these same coordinate sums. The [signature enumeration](../code/frame/check_eight_balanced_residues.py) leaves either all residue counts of its diagonal labels equal to $h$, or a split $h-1,h+1$ in each family. The latter would give a total $2$ modulo four in each family, whether the colour uses even or odd labels. Thus its label counts are uniform, which in that enumeration also forces uniform counts for the other colour.

The remaining centred-colour alternative is treated by the [centred even-square argument](bichromatic-centred-even-square.md).

## Quarter-class means for odd $h$ and uniform empty residues

Suppose $h\ge3$ is odd and each residue modulo four has $h$ empty rows and $h$ empty columns. Then the means $t_x,t_y$ of all empty coordinates on the two axes lie in $\mathbb Z+1/2$. The smaller difference pool of size $h-1$ has mean $t_y-t_x$, and the smaller sum pool of size $h-1$ has mean $t_y+t_x$.

By the [residue classification](bichromatic-eight-balanced.md) and reflecting one axis if needed, we may take the even colour's differences and the odd colour's sums to be the unbalanced families. Translate the two integer origins so that the small difference pool is in residue zero and the small sum pool is in residue one. The two congruences prescribing the translations are compatible since the target residues have the same respective parities as the initial residues. Write $x_i,y_i$ for the coordinate means of the column and row classes $i$.

On an odd square of side $h$, suppose the difference pool $D$ has $h-1$ occurrences and the sum pool $S$ has $h$. Write $x,y$ for the two coordinate means. The first-moment identity gives $\operatorname{mean}(S)=y+x$. The two coordinate classes have a common centred square sum $V$. Writing $V_D,V_S$ for the centred square sums of the label pools and $d=\operatorname{mean}(D)$, one has
$$V_S=\frac4{h+1}V+\frac h{h-2}V_D-h(h-1)(d-y+x)^2. \tag{1}$$
To check both second-moment claims, centre the axes at $x,y$. Put $p_i=[z^i](1-z)^{h-1}(1+z)^h$ and $j=h-2,h-1$. Apply the leading-coefficient interpolation functional to $xP$ and $yP$ in these centred variables. The terms of weight two in each identity, after multiplication by two, are
$$p_{j+2}X_2+p_jY_2-[z^j](1-z)^{h-3}(1+z)^h\,(D_2-D_1^2)-[z^j](1-z)^{h-1}(1+z)^{h-2}\,S_2=0.$$
Here $D_1=(h-1)(d-y+x)$, and the square sums in this display are about the translated grid origin and its translated label origins. In the two equations the $X_2,Y_2$ coefficients are interchanged and unequal, while the label coefficients agree. This yields $X_2=Y_2=V$. The coefficient ratios in either row give $S_2=4V/(h+1)+h(D_2-D_1^2)/(h-2)$ by binomial expansion. Since $D_2-D_1^2=V_D-(h-1)(h-2)(d-y+x)^2$, this is (1). Reflection in a coordinate gives the interchanged version when the small pool consists of sums.

The small even-colour squares are $(i,i)$ for all four residues. The small odd-colour squares are $(0,1),(1,0),(2,3),(3,2)$, writing columns first. Consequently one value $V_A$ is common to the coordinate classes $0,1$ on both axes, and another value $V_B$ is common to $2,3$. The means of the balanced pools in these squares force
$$x_0-x_2=-(x_1-x_3)=-(y_0-y_2)=y_1-y_3=z.$$
For instance $(0,0),(2,2)$ use the same balanced sum pool and $(0,1),(2,3)$ the same balanced difference pool. The other two equalities follow by the same pairings on $(1,1),(3,3)$ and $(1,0),(3,2)$. Here $z\ne0$ since $h(x_0-x_2)\equiv2\pmod4$.

Write $\bar x_e,\bar x_o,\bar y_e,\bar y_o$ for the empty parity means. The means $y_i-x_i$ on the pair $i=0,2$ are $\bar y_e-\bar x_e-z,\bar y_e-\bar x_e+z$, respectively. On the pair $i=1,3$ they are $\bar y_o-\bar x_o+z,\bar y_o-\bar x_o-z$. In each pair (1) has the same two label pools. Subtracting within each pair and comparing the two expressions for $4(V_A-V_B)/(h+1)$ gives
$$4h(h-1)z(d-\bar y_e+\bar x_e)=-4h(h-1)z(d-\bar y_o+\bar x_o).$$
Hence $d=t_y-t_x$. For the odd-colour squares, the coordinate sum means on $(0,1),(2,3)$ are $\bar x_e+\bar y_o\pm z$, and those on $(1,0),(3,2)$ are $\bar x_o+\bar y_e\mp z$. The same subtraction in the interchanged form of (1) gives the small sum pool's mean $t_y+t_x$.

Each empty-axis total is $2$ modulo four since each residue occurs $h$ times. Because $4h$ coordinates occur on each axis, both $t_y-t_x$ and $t_y+t_x$ have denominators dividing $h$. They are means of pools of size $h-1$, so both are integers. Thus $2t_x,2t_y$ are integers, and an integral axis mean would give an empty-axis total divisible by four. Both means are half-integers as asserted.
