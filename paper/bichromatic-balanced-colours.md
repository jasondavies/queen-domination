# Balanced half-size covers on boards of order divisible by four

Let $n=4m$, and number both board axes from $0$ to $4m-1$. Suppose $2m$ queens dominate the board using both colours. The [equal-count theorem](bichromatic-unequal-colours.md) gives $m$ queens of each colour. First assume $m\ge3$ is odd. The last section treats an even-$m$ case.

**Theorem.** Up to interchanging axes and their parity labels, the two classes of empty rows have sizes $(m,m)$, and the two classes of empty columns have sizes $(m+1,m-1+e)$ with $e\in\{0,1,2\}$. Every occupied row contains one queen, and all occupied sum diagonals and difference diagonals contain one queen each. The two colours have the same integer mean column coordinate. The mean row coordinate of all queens is the board midpoint. Reflecting the odd empty rows about that midpoint gives a set with the same first and second power sums as the even empty rows.

## Empty lines and their means

Write $C_i,R_j$ for the sets of empty column and row indices of parity $i,j$. All four are nonempty by [Weakley, Lemma 6](https://doi.org/10.37236/10617). We use the [diagonal grid lemma](bichromatic-half-bound-mod16.md): if $g$ queens cover $C\times R$ diagonally, then $\lceil|C|/2\rceil+\lceil|R|/2\rceil\le g+1$. At equality, an even-sized nonempty axis set has the same mean as the corresponding queen coordinates.

Each axis has at least $2m$ empty lines. On their full Cartesian grid take $g=2m$. The lemma implies that at most one axis has more than $2m$ empty lines and that the excess is at most two. On each parity grid take $g=m$. The largest parity class on each axis has at least $m$ lines, so its ceiling half-size is at least $(m+1)/2$. The sum of the two largest ceiling half-sizes is at most $m+1$. Thus both equal $(m+1)/2$ and no class exceeds $m+1$ lines.

If there are no repeated rows or columns, each axis has profile $(m,m)$ or $(m+1,m-1)$. The number of queens on odd rows plus the number on odd columns has parity $m$, the number of queens with $x+y$ odd. The profiles must therefore differ between the axes. Transpose so the columns have the larger class. If there are repeated lines, transpose so these are columns. Then both column classes have at least $m$ empty lines. If one row class had $m+1$ empty lines, each colour's grid there would attain equality. Its row mean would equal the mean of those $m+1$ empty rows, an integer because $m$ and $m+1$ are coprime. But the full $2m$-queen grid also attains equality when there are $2m+1$ or $2m+2$ empty columns. The queen row mean then equals the mean of the $2m$ empty rows. All rows are singly occupied or empty, so that mean is $(4m-1)/2$. This proves the claimed profiles.

Write $C_H$ for a column class of size $m+1$. Each colour covers a grid $C_H\times R_j$ of size $(m+1)\times m$. Equality gives both colours the same column mean $t=\sum C_H/(m+1)$, an integer by coprimality. On one such grid, the column span is at least the row span. Otherwise its two extreme rows contain $2m+2$ targets and each diagonal hits at most one. When the column span is greater, the extreme columns contain $2m$ targets and each diagonal hits at most one. At equal spans, the extreme rows contain $2m+2$ targets and only two corner-to-corner diagonals can hit both rows. Thus at least $2m$ distinct diagonals are needed in either case. This applies to each colour and proves the assertion about repetitions on diagonals.

## Two moment identities

For one colour write $P(x,y)=\prod_{(u,v)}((y-v)^2-(x-u)^2)$ and $L=y^2-x^2$. Let $A=\sum u$, $B=\sum v$, $K=\sum u^2$, $M=\sum v^2$ and $J=\sum uv$ in the chosen coordinates. The three highest homogeneous parts of $P$ are

$$L^m,\qquad 2(Ax-By)L^{m-1},\qquad (M-K)L^{m-1}+\big[2(A^2-K)x^2-4(AB-J)xy+2(B^2-M)y^2\big]L^{m-2}.$$

Use the interpolation functional which takes the leading coefficient of the remainder on the chosen coordinate set. Translate both axes to the queen means of this colour, so $A=B=0$ and $\sum C_H=0$ in translated coordinates. Restrict $R_j$ to any $m-1$ elements. The product functional on $C_H$ and this subset requires exponents at least $m,m-2$, both odd. The top degree can contribute only through $x^{m+1}y^{m-1}$, whose functional vanishes because $\sum C_H=0$. The next degree vanishes identically. In degree $2m-2$ only $4JxyL^{m-2}$ contributes, with nonzero binomial coefficient. Thus $J=0$ in these coordinates: each colour has zero covariance. Since the two colours share their column mean, the entire placement has zero covariance.

In board-centred coordinates let $A_*,B_*,J_*$ be the sums for all $k=2m$ queens. Zero covariance gives $kJ_*=A_*B_*$, while the [mixed coordinate identity of Howe et al., Theorem 4.1](https://hexagonmath.org/pdf/2611.00974v1#page=4) gives $kJ_*=(4k-3)A_*B_*$. The integer $t$ differs from the half-integer board midpoint, so $A_*\ne0$ and $B_*=0$. The $2m$ empty rows also have the board midpoint as their mean.

We record the second identity in the original board coordinates. Put $S_j=\sum_{r\in R_j}r$ and let $V_j$ be the sum of queen row coordinates for the colour covering $C_H\times R_j$. Then

$$ (m+1)(V_j-S_j)^2+m\sum_{r\in R_j}r^2-S_j^2=m\sum_{c\in C_H}(c-t)^2. \tag{1} $$

To see this, first take any diagonally covered grid $X\times Y$ with $|X|=|Y|=m$. Translate the grid axes to their respective means. In these coordinates write $Q_X=\sum X^2$ and $Q_Y=\sum Y^2$ for the sums of squares. On each axis the interpolation functional applied to powers of degree $m-1,m,m+1$ gives $1,0,Q_X/2$ or $1,0,Q_Y/2$. Set $s=(m-1)/2$ and $f=(-1)^s\binom{2s}{s}$. Applying the product functional to the three displayed homogeneous parts of $P$ gives, after division by $f$, respectively $m(Q_Y-Q_X)/(m+1)$, zero and $B^2-A^2$. Thus $(m+1)A^2+mQ_X=(m+1)B^2+mQ_Y$. Now take $X=C_H\setminus\{w\}$ and $Y=R_j$. In the centred coordinates of $X$, $A=w-t$ and $mQ_X=m\sum_{c\in C_H}(c-t)^2-(m+1)(w-t)^2$. This proves (1).

The row midpoint identity gives $V_0+V_1=S_0+S_1=m(4m-1)$, hence $(V_0-S_0)^2=(V_1-S_1)^2$. Subtracting (1) shows that the two row sets have equal variances. The sets $R_0$ and $\{4m-1-r:r\in R_1\}$ have the same size, sum and variance. This proves the theorem.

## Refinement modulo four at $n\equiv12\pmod{16}$

Suppose $m=4l-1\ge7$. After reflecting columns if necessary, the class $C_H$ can be chosen even with $t$ even. For $e=0,1$, first make $C_H$ even. There are $m$ queens on odd rows and $m$ queens of each colour. If $p$ is the number in even columns and even rows, the number in even columns and odd rows is also $p$, by subtracting the odd-row total from the even-colour total. Thus the queen count in even columns is even. Exactly $m-1$ even columns are occupied, so for $e\le1$ each is singly occupied. Each colour therefore has $(m+1)/2=2l$ queens in odd columns. Its column sum $mt$ is even. For $e=2$ each column parity class has size $m+1$ and mean $t$. Select the one of the same parity as $t$ and reflect the columns if needed. Again each colour has the same number of queens in odd columns, and that number is even since $t$ is even. There are $m-1$ occupied odd columns and only two excess occurrences on the whole board, so this number is $2l$ per colour. In all cases there are $2l-1$ queens of each colour in even columns.

Let $c_a,r_b$ denote counts of empty coordinates of residues $a,b$ modulo four. A target in the corresponding residue grid can use only differences $b-a$ and sums $b+a$ modulo four. A rectangle with $u,v$ nonempty sides requires at least $u+v-2$ diagonal labels, by its perimeter for $u,v\ge2$ and direct counting for a singleton side. All residue sets are nonempty here. The $m+1$ members of $C_H$ meet both residues because each residue occurs only $m$ times on the board. If the $m$ empty rows of a given parity had only one residue, the two rectangles against $C_H$ would together require at least $(m+1)+2m-4>2m$ labels from their one colour. Their label pools are disjoint. With both row residues present, the same argument against a single-residue small column class would require at least $2(m-1)+m-4>2m$ labels.

In one parity grid let $c,r$ be its side sizes and let $d_c,d_r$ be the signed differences of the two residue counts on each axis. The four residue rectangles draw from two disjoint diagonal pools. Opposite corners of the $2\times2$ array use the same pool. Summing the larger perimeter requirement from each pair gives

$$ c+r-4+\tfrac12\big(|d_c+d_r|+|d_c-d_r|\big)\le2m. $$

Thus $\max(|d_c|,|d_r|)\le2m+4-c-r$. For $C_H\times R_j$ this gives $|d_c|\le2$ by evenness, and $|d_r|\le3$. Also $\sum C_H=(m+1)t$ is divisible by four, so $c_2$ is even and $c_0-c_2$ is divisible by four. Consequently $c_0=c_2=2l$.

Take $j=0$ and put $b=r_2$. Then $2l-2\le b\le2l+1$. The colour here is even, so $V_0$ is even since its column sum is even. Reduce (1) modulo 16. Its first term vanishes since $4\mid m+1$ and $V_0-S_0$ is even. Divide the remaining terms by four. Among the $4l$ integers $(c-t)/2$, exactly $2l$ are odd. Among the integers $r/2$ for $r\in R_0$, exactly $b$ are odd. As squares are zero or one modulo four this gives

$$3b-(b\bmod 2)\equiv2l\pmod4.$$

Only $b=2l-1,2l$ survive in the indicated interval. Reflecting the rows makes the same argument apply to the odd row class. The two reflected row sets in the theorem have equal sums, so their counts of indices $2\pmod4$ agree modulo two. Both counts lie in the same pair of consecutive integers and therefore agree. In particular $(r_0,r_1,r_2,r_3)=(m-b,b,b,m-b)$.

The odd empty column class has at least $2l$ elements in one of its two residues. This is immediate for $e\ge1$. For $e=0$, its size is $m-1$ and its sum is $2m(4m-1)-(3m+1)t\equiv2\pmod4$. Thus $c_3$ is even, so $c_1-c_3\equiv2\pmod4$. The perimeter bound above gives $|c_1-c_3|\le5$, hence the counts are $2l-2,2l$ in some order.

Write $D_a,S_a$ for the numbers of occupied difference and sum diagonals of residue $a$ modulo four. A $(2l)\times(2l-1)$ rectangle requires at least $4l-2$ diagonal labels. Indeed, at the perimeter bound $d+s=4l-3=N$ the product of $d$ difference and $s$ sum factors vanishes on the rectangle, forcing the middle coefficient $[u^{2l-1}](1-u)^d(1+u)^{N-d}$ to vanish by grid interpolation. For $k=2l-1$ the binomial identity

$$\binom Nd[u^k](1-u)^d(1+u)^{N-d}=\binom Nk[u^d](1-u)^k(1+u)^{N-k}$$

follows by expanding both sides. The polynomial on the right is $(1-u)(1-u^2)^{2l-2}$, which has no zero coefficients through degree $N$.

Use the odd column residue of size at least $2l$. Against either row parity it meets two row residue classes of size at least $2l-1$, so both diagonal pools require at least $4l-2$ labels. Each pool has odd size: each of the $2l-1$ even-column queens of the relevant colour supplies one of its two labels, and every odd-column queen supplies either both or neither. Indeed a queen's sum minus its difference is twice its column coordinate. All labels in a family are distinct. The two pools therefore each have size $4l-1=m$. On odd columns these pools have sizes $D_a+S_{a+2}$ and $D_{a+2}+S_a$. Since $S_a+S_{a+2}=m$, we obtain $D_a=S_a$ for every residue $a$.

On even columns the pools have sizes $2D_a,2D_{a+2}$. For each row parity both pools again contain at least $4l-2$ labels by the same rectangle bound. Thus $\{D_a,D_{a+2}\}=\{2l-1,2l\}$. For each colour use its smaller pool and the row residue class of size $2l$. The corresponding even column residue class has size $2l$, so this $(2l)\times(2l)$ grid has exactly $2l-1$ available diagonals in each family. Its rectangle is a square: unequal spans would make two opposite sides require $4l$ distinct diagonals. Its $8l-4$ boundary targets saturate all $4l-2$ labels, with every line covering two distinct boundary targets and every target covered once.

Pair the $2l-1$ difference labels with the $2l-1$ sum labels in any bijection. Their intersection points have integral coordinates because both labels have the same residue modulo four. The same pool covers the opposite residue cell of its parity grid, of size $(2l)\times(2l-1)$. Both residue cells attain equality in the diagonal grid lemma and both column sets have even size. Each of the two even column residue classes therefore has the mean column coordinate of the same $2l-1$ points. Their union is $C_H$, so both means equal $t$. These squares give the [reflection of the empty rows](bichromatic-sharp-squares.md) used in the [exclusion of the full cover](bichromatic-wide-frames.md).

## Four equal parity grids when $m$ is even

Suppose each parity has exactly $m$ empty columns and exactly $m$ empty rows. Then each occupied row and column holds one queen. If $m=2h$, all four coordinate parity classes contain $h$ queens, by the row, column and colour totals.

For $m\ge2$ even, consider any $m$ points $(u_i,v_i)$ whose diagonals cover $C\times R$ with $|C|=|R|=m$. Put $a=\sum C$, $b=\sum R$, $U=\sum u_i$, $V=\sum v_i$ and $J=\sum u_iv_i$. Then

$$mJ-UV=(m-1)(a-U)(b-V).$$

To see this, apply the [grid interpolation functional](bichromatic-half-bound-mod16.md) to $P=\prod_i((y-v_i)^2-(x-u_i)^2)$. Divide by the coefficient $(-1)^h\binom{m}{h}$ of $x^my^m$ in its highest-degree part. The degree-$2m$ term contributes $ab$. The degree-$(2m-1)$ part $2(xU-yV)(y^2-x^2)^{m-1}$ contributes $-bU-aV$. In degree $2m-2$, only the mixed term $-4(UV-J)xy(y^2-x^2)^{m-2}$ contributes, giving $m(UV-J)/(m-1)$ after division. The total vanishes, giving the identity.

For $n\equiv8\pmod{16}$, $h$ is odd. In the four-equal-grid case, **the counts of empty lines in all four residue classes modulo four, on both axes, have the same parity**. Indeed $a,b$ are even on each grid, and $U,V$ are odd because precisely $h$ queens of each colour have odd coordinates on each axis. Expanding the identity modulo four gives $m(J-UV)\equiv a+b\pmod4$. On the even-square grids $J$ is odd, since the $h$ odd-odd queens contribute one each modulo two. On the odd-square grids $J$ is even. Consequently $a+b$ is $0$ modulo four when the row and column parities agree, and $2$ otherwise. If $c_i,r_i$ count empty columns and rows in residue $i$ modulo four, the two column sums are $2c_2$ and $m+2c_3$ modulo four, and the row sums have the analogous form. Substitution gives $c_2\equiv c_3\equiv r_2\equiv r_3\pmod2$. The other four counts have that same parity since the two counts in each parity class sum to $m$.

## The two square grids at orders $4$ modulo $16$

Let $m=4l+1\ge9$; the preceding odd-$m$ theorem applies. We can take $C_H$ even and $t$ odd. For $e\le1$ reflect the high class to even indices. The number of queens in even columns is even, so its $m-1$ occupied columns hold exactly $m-1$ queens, $2l$ of each colour. Each colour has $2l+1$ queens in odd columns, giving odd column sum $mt$. For $e=2$ both empty column classes have size $m+1$ and mean $t$. Choose the one of parity opposite to $t$ and reflect to make it even. The even-column queen count of each colour is even: its column sum $mt$ is odd, and it has odd size. The total in even columns is between $m-1$ and $m+1$, so is again $m-1$ as it is divisible by four.

Use the imbalance bound above on $C_H\times R_j$. The two even column residues both have size $2l+1$: their sizes differ by at most two, and $\sum C_H=(m+1)t\equiv2\pmod4$ makes $c_2$ odd. The count $b=r_2$ lies between $2l-1$ and $2l+2$. For the even colour $V_0-S_0$ is odd, since the number of its odd rows equals the number of its odd columns. In (1) we have
$$\sum_{c\in C_H}(c-t)^2=\sum c^2-(m+1)t^2\equiv4(2l+1)-(m+1)\pmod{16}.$$
As $(m+1)$ is even, $(m+1)(V_0-S_0)^2\equiv m+1\pmod{16}$. Reducing (1) modulo 16 and dividing the resulting congruence by four gives $b-(b\bmod2)\equiv2l\pmod4$. Thus $b=2l$ or $2l+1$. Reflecting the rows gives the same choice for the reflected odd class, and the equal first moments of the two reflected row sets force equality of these counts. In particular each row parity splits into $2l$ and $2l+1$.

The odd column class has some residue of size at least $2l+1$. For $e=0$ its coordinate sum is $2m(4m-1)-(3m+1)t\equiv2\pmod4$, so $c_3$ is odd and its two residues cannot both have size $2l$. For $e\ge1$ the assertion follows by cardinality. Both diagonal pools on even columns and both on odd columns therefore each cover a grid with at least $2l+1$ columns and $2l$ rows. They need at least $4l$ labels. At total $4l-1$, the middle coefficient cannot vanish by the binomial identity used above, now with dual polynomial $(1-z)(1-z^2)^{2l-1}$. This argument also applies to larger sets by restriction.

For even columns each pool has odd size: each of the $2l+1$ odd-column queens contributes one label and the others contribute zero or two. The pools must each have size $4l+1=m$. Hence $D_a+S_a=m$ and $D_a=S_{a+2}$ for all $a$ modulo four. On odd columns the pools consequently have sizes $2D_a$ and $2D_{a+2}$. Each is at least $4l$, so the two difference counts are $2l,2l+1$ in each colour. For either row parity take its residue of size $2l+1$. Its grid with **each** of the two even-column residues has $(2l+1)^2$ targets and at most $4l+1$ available labels, split $2l,2l+1$ between families. Both bounding rectangles are squares, since unequal spans would require at least $4l+2$ labels. Thus the two even-column residue sets and both larger row residue sets all have the same span. Their multisets of absolute distances from their respective midpoints also coincide: the boundary count by absolute radius in the [order-130 square argument](bichromatic-odd-half-frames.md) uses only the side size and the one extra line above the perimeter bound.

For $m\equiv3\pmod4$ the [reflection and spacing argument](bichromatic-wide-frames.md) excludes the whole progression.
