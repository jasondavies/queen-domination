# Anti-transposition with one matched queen colour

Let $m=2h\ge6$. Use the [four-grid normalization](bichromatic-eight-means.md) with $t=u=1$, $v^2\ne1$. The four empty parity sets $X_0,X_1,Y_0,Y_1$ have size $m$ and respective sums $1,-1,1,-1$. The coordinate sums of the two queen colours are $(1,-1)$ and $(v,v)$. Colour $i\mathbin{\mathrm{xor}}j$ covers $X_i\times Y_j$ and its diagonal multisets are $D_{i\mathbin{\mathrm{xor}}j},S_{i\mathbin{\mathrm{xor}}j}$, with difference convention $y-x$. We prove

$$
X_i=-Y_{1-i},\qquad S_0=-S_0,\qquad S_1'= -S_1',\qquad
S_1'=S_1\mathbin{\dot\cup}\{-2v\}.
$$

### The first five moments

On the two grids of colour one the queen means differ from both grid means, so the [even-square variance identity](bichromatic-even-square-variance.md) gives $p_2(X_i)=p_2(Y_{1-i})$. Here $p_w$ is the sum of $w$th powers. The weight-three identities give

$$p_3(X_i)=-p_3(Y_{1-i}),\qquad p_3(S_0)=0,\qquad p_3(S_1)=(2v)^3.$$

For the computation, order the eight moments as $X_0,X_1,Y_0,Y_1,D_0,S_0,D_1,S_1$. Use the first moments $(1,-1,1,-1,-2,0,0,2v)$ and second moments $(a,b,b,a,d_0,s_0,d_1,s_1)$. The weight-two equations determine $d_0,d_1$. The six cubic rows from grids $00,01,10$ and the two full-grid rows determine the eight cubic moments. With the binomial normalization in the four-grid calculation their determinant is

$$
\frac{4h^{10}}{729(h+1)^4(2h-1)^4(2h+1)^2(4h-1)^2}.
$$

Substituting into the two unused cubic rows determines $s_0$ and yields the identities above. The [symbolic verifier](../code/frame/check_aligned_anti_reflection.py) keeps $a,b,s_1,v$ free.

Use $S_1'$ in place of $S_1$ from now on. The enlarged covering polynomial still vanishes on both of its grids. Compare the inputs on $X_i\times Y_j$ with those on $-Y_{1-i}\times(-X_{1-j})$. This is the image of the grid $X_{1-j}\times Y_{1-i}$ under $(x,y)\mapsto(-y,-x)$. Differences are fixed, sums are negated, and the associated colour is unchanged. All input moments through degree three agree by the preceding identities.

Set $H_i=p_4(X_i)-p_4(Y_{1-i})$. The fourth-power changes on columns and rows are $H_i,-H_{1-j}$, and every fourth-power label change is zero. On grid $00$ the row with multiplier $xy$ gives $H_0=H_1$, since the coefficients of $z^{m-2}$ and $z^{m+2}$ in $(1-z^2)^m$ agree and are nonzero. Write their common value as $H$.

At weight five the unknowns are $H$, the two changes $p_5(X_i)+p_5(Y_{1-i})$, and the two changes $2p_5(S_0),2p_5(S_1')$. Take the four rows of grid $00$ with multiplier $x^a y^{3-a}$ for $a=0,1,2,3$, followed by the row of grid $01$ with multiplier $y^2$. Each row is the difference of the two product interpolation functionals divided by $(-1)^h\binom{2h}{h}$. The determinant in the listed column order is

$$
\frac{h^4(2h+1)^2}{500(h+1)^3(h+2)^2(2h-3)^2(2h-1)^2}.
$$

This second identity is checked by the same verifier. Its first column includes the degree-four change multiplied by the degree-one terms of the functional. Hence $H=0$ and all input moments through degree five agree.

### Lifting the reflection

For $6\le w\le m$, assume equality below weight $w$. On $X_i\times Y_{1-i}$ write $c_j=[z^j](1-z^2)^m(1+z)$ and $b_j=[z^j](1-z)^m(1+z)^{m+1-w}$. Let $U_i=p_w(X_i)-(-1)^w p_w(Y_{1-i})$. The row change on this grid is $-(-1)^wU_i$ and its difference labels are fixed. After cancellation of lower moments the equations become

$$
 \big(c_{j+w}-(-1)^wc_j\big)U_i
 = b_j\big(1-(-1)^w\big)p_w(S_1'),
 \qquad m+2-w\le j\le m-1 .
$$

For even $w\ge6$, take $j=m-2$. The two coefficients on the left have binomial magnitudes $\binom m{h-1+w/2}$ and $\binom m{h-1}$, which differ. This gives $U_0=U_1=0$.

For odd $w\ge7$ put $V_j=c_{j+w}+c_j$ and $N=2m+1-w$. The coefficients $b_j$ satisfy

$$ (j+1)b_{j+1}+(N-j+1)b_{j-1}=(1-w)b_j. $$

The left side minus the right side evaluated on $V_j$ is $w(e_j-e_{j+w+1})$, where $e_j=c_j-c_{j-1}=[z^j](1-z^2)^{m+1}$. At two distinct even interior indices $j=2k$, the terms have binomial magnitudes $\binom{m+1}k$ and $\binom{m+1}{k+(w+1)/2}$. These coincide for at most one $k$. Therefore $V_j$ fails the recurrence on the interval. The $b_j$ cannot vanish throughout it since consecutive zeros propagate to $b_0=1$. The two vectors are independent, giving $U_0=U_1=p_w(S_1')=0$. On grid $00$ only $2p_w(S_0)$ remains. Its coefficients come from $(1-z)^m(1+z)^{m-w}$ on $m+1-w\le j\le m-1$ and cannot all vanish, by the same consecutive-zero argument.

Newton's identities now identify both degree-$m$ axes and the degree-$m$ sum family with their reflected images. On grid $01$ at weight $m+1$ only the last power-sum change of $S_1'$ remains. Its coefficient at $j=m-1$ in $(1-z)^m$ is nonzero. This proves the three multiset identities.

### Coordinates on the board

Let $c,r$ be the physical mean column and row of colour zero. These are also the physical means of $X_0,Y_1$, respectively. Relative to them the sums in both label families of this colour vanish. Its sum-label origin has not moved in normalized coordinates, since the translation vector is $(1/m,-1/m)$. Thus its centred sum-label third moment still vanishes. The [one-matched-coordinate lemma](bichromatic-centred-even-square.md#one-matched-coordinate) applied to its first grid also gives vanishing centred difference-label third moment. Applying the column and row conclusions to the two grids, its translated labels are one symmetric multiset $L=-L$ in both slopes, and both matched axes are symmetric about their respective means. In particular $c,r$ are integers, since each axis is of one physical parity.

In these physical coordinates the anti-transposition just proved has the form $X_0=-Y_1$, $X_1=-Y_0$ after each axis uses its own matched mean as origin. Write $K=X_0=Y_1=-K$ and $F=X_1=-Y_0$, with $f$ the nonzero mean of $F$. Let $U,V$ denote the translated column and row sums of colour one. Its coordinate sums relative to the full empty means are equal, giving $U-V=mf$. On the physical board, all occupied lines are singly occupied. Writing $b=(4m-1)/2$ and adding the empty and occupied sums on each axis gives

$$4m(b-c)=mf+U,\qquad 4m(b-r)=-mf+V,\qquad 4(r-c)=3f.$$
