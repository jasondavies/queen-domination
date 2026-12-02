# Weakley's conjecture at orders congruent to 2 modulo 32

**Theorem.** Every dominating set of $n/2$ queens on $Q_n$ is monochromatic when $n\equiv2\pmod{32}$. Together with the other [odd-half reductions](bichromatic-odd-half-frames.md), this resolves Conjecture 4 whenever $n/2$ is odd. In this progression the half-board bound is attained exactly at $2$ and $130$, by the [monochromatic classification](queen-domination-half-bound.tex#L98). In particular $\gamma(Q_{98})=i(Q_{98})=50$ by the independent upper bound in [Weakley, Proposition 21](https://doi.org/10.37236/10617).

Write $n=4m+2$, $k=2m+1$, $h=m/2$. The established small orders $2,34,66$ let us assume $m\ge24$, a multiple of eight. Suppose a bichromatic half-size cover exists. Its occupied rows and columns are distinct. Orient the board with both larger empty parity classes even. The [axis reduction](bichromatic-odd-half-frames.md) gives either identical empty axes, or $R=2k-2-C$ with $\sum C=k(k-1)$. In the latter case use $y=2k-2-\mathrm{row}$ for now. In both descriptions the empty grid becomes $X\times X$, and the minority differences are invariant under negation. In the reflected description these differences are the original minority sums subtracted from $2k-2$, so this last assertion follows from minority sum symmetry about $2k-2$ as a label value. The minority has $m$ queens on opposite coordinate parities. The [residue counts](bichromatic-odd-half-quarters.md) are unaffected in the odd label classes by the optional reflection, which interchanges and relabels the two families. Each odd residue in each family still has $h$ occurrences.

## Symmetry of the low coordinates

On either identical axis write $A,F$ for the two even residue classes of sizes $h+1,h$ and $B_1,B_2$ for the two odd classes of size $h$. Set $H=A\cup F$ and $L=B_1\cup B_2$. Translate both axes by the mean $t$ of $L$. Residue names below refer to the classes before this translation. For $i=1,2$ write $D_i,S_i$ for the two label multisets covering $A\times B_i$, and put $i'=3-i$. The very same pair $D_i,S_i$ covers $F\times B_{i'}$ since shifting both axis residues by two preserves the label residues. Also $D_2=-D_1$ since the two difference residues are opposites. Translating the axes equally preserves that relation.

For any grid of size $(g+1)\times g$, $g$ even, covered by $g$ labels of each slope, pair the two label lists arbitrarily as coordinates $u=(s-d)/2,v=(s+d)/2$. The mean of $v$ equals the mean of the shorter axis by the [grid mean identity](bichromatic-half-bound-mod16.md). Also $\operatorname{Var}(D)=\operatorname{Var}(S)$. To see this, centre at the virtual coordinate means and delete any column to obtain a $g\times g$ square of target coordinates. In the leading-coefficient interpolation identity at exponents $(g-1,g-1)$, the top term $(y^2-x^2)^g$ contributes zero since the short axis has sum zero. The degree $2g-1$ term vanishes by centring. The degree $2g-2$ mixed term is $4xy(y^2-x^2)^{g-2}\sum uv$, with nonzero coefficient at those exponents. Thus the covariance is zero, which is the stated equality of variances.

Apply this to $A\times B_i$ and to $H\times L$. The four smaller label variances are equal because $D_2=-D_1$. Put $b=\mathrm{mean}(B_1)$, so $\mathrm{mean}(B_2)=-b$, and let $v=\mathrm{mean}(D_1)$. The complementary difference mean is $-v$ and the sum means are $2b-v,v-2b$. The full two label variances agree. Subtracting the common within-class variance gives $v^2=(2b-v)^2$. Thus $b=0$ or $v=b$.

Reflect the ordinate in zero. If $b=0$, compare each small grid with its own reflection. Otherwise compare $A\times B_i$ with the reflection of $A\times B_{i'}$ and use the corresponding exchange on the grids with column set $F$. Write $\sigma$ for the identity or exchange chosen this way. For the pool $D_i,S_i$ the comparison pool is $-S_{\sigma(i)},-D_{\sigma(i)}$. The row means agree in each comparison, as do the label means by the preceding alternatives. The label second moments agree since their variances agree.

Here are the interpolation details proving agreement in all degrees. For a fixed column set, compare two coverings of a grid by $g$ labels of each family with $g$ row coordinates. Suppose all corresponding moments below degree $r$ agree. Write $Y,U,V$ for the changes in the degree-$r$ power sums of the rows, differences and sums. Put
$$
c_j=[z^j](1-z^2)^g,\qquad f_j=[z^j](1-z)^{g-r}(1+z)^g.
$$
The comparison equations are
$$
c_jY=f_j\big(U+(-1)^j V\big).
\tag{1}
$$
For $g+1$ columns they hold for $g+1-r\le j\le g$, and for $g$ columns for $g+1-r\le j\le g-1$. Indeed multiply the diagonal polynomial by $x^ay^{r-e-a}$, where $e=1$ or $2$ respectively and $0\le a\le r-e$. Apply the two leading-coefficient interpolation functionals; $j$ is the number of columns minus $1+a$. Products of lower moments cancel. The row contribution uses the term $p_r/r$ in the complete homogeneous symmetric polynomial of degree $r$, while a root polynomial contributes $-p_r/r$. The column set is fixed. This gives (1), as in the [grid moment calculation](bichromatic-odd-half-frames.md).

At degree two, $j=h$ on each $A$ grid shows equality of the row second moments, since $U=V=0$. At degree three, $j=h-1$ gives $U_i=V_i$ in each pool. The corresponding coefficient $f_{h-1}$ is nonzero by expanding $(1-z^2)^{h-3}(1+z)^3$. Comparing $j=h-2$ on the $A$ and $F$ grids for the same pool shows that the two row changes are equal, say $Y$. For even $g$, at $j=g-2,g$ the ratio $f_j/c_j$ for $r=3$ equals
$$q_g=-\frac{g+2}{4(g-1)}.$$
Thus $Y=2q_h U_i$ for either pool and $U_1=U_2=U$. Now compare the full $H\times L$ grid with its ordinate reflection. Its row change is $2Y$ and each label change is $2U$, by addition of the constituent power sums. Equation (1) gives $2Y=4q_{2h}U$. Since $q_{2h}\ne q_h$, all third-moment changes vanish.

At $4\le r\le h$, apply (1) on each $A$ grid. Some odd index has $f_j\ne0$ since the range includes two successive odd indices, and the three-term recurrence
$$r f_j=(j+1)f_{j+1}+(2g-r-j+1)f_{j-1}$$
prevents simultaneous zeros two places apart. Hence $U=V$. On the even indices the vectors $(f_j)$ and $(c_j)$ are independent. For $r=4$, the ratio $f_j/c_j$ at $j=g$ minus that at $g-2$ is $(g+1)/((g-3)(g-1))$. For $r\ge5$ there are at least three consecutive even indices spaced two apart. Put $N=2g-r$ and replace $j$ by $j'=N-j$. Then $f_{j'}=(-1)^r f_j$ and $c_{j'+r}=c_j$. If there were proportionality, inserting $c_{j'+r}$ into the twice-iterated recurrence at the middle index gives
$$r^2=r\left(\frac{(j'+1)(N-j')}{j'+r+2}-(N-j'+1)\right)<0.$$
The ratios used in this substitution are $c_{j'+r+2}/c_{j'+r}=-(N-j')/(j'+r+2)$ and $c_{j'+r-2}/c_{j'+r}=-(j'+r)/(N-j'+2)$. Zero proportionality is excluded by the three-term recurrence. Thus (1) forces $U=V=Y=0$ at every remaining degree.

All compared multisets have $h$ roots, so Newton's identities give $B_i=-B_{\sigma(i)}$ and $D_i=-S_{\sigma(i)}$. Consequently $L=-L$ and the two full minority label families agree and are symmetric, using $D_2=-D_1$. Since reflection in $t$ takes odd board indices to odd board indices, $t$ is integral. The minority labels are odd.

## The centre of the full square

The common symmetric minority diagonals cover $(H\cup(-H))\times L$. The perimeter bound gives $|H\cup(-H)|\le m+2$. If the hull has size $m+2$, the [spacing and interval argument](bichromatic-concentric-axes.md#the-two-possible-spacings) excludes it. That argument requires only the properties just proved, independent of the majority residue counts. Hence $H=-H$, and its odd cardinality implies $0\in H$. Since the high board indices were even, $t$ is even. The centred low coordinates are odd. At $x=0$, the $m$ low rows force all members of $L$ into the common minority label set of size $m$. Thus each minority family uses precisely $L$, once per label.

If the rows were transformed by $y=2k-2-\mathrm{row}$, the original column set has mean $k-1$ by the axis reduction. Now $X-t$ is symmetric, so $t=k-1$. Undoing the transformation leaves the physical empty rows and columns identical, both symmetric about $k-1$. The physical minority families in these centred axes are still $L$, since undoing the reflection interchanges the two symmetric label sets.

In the alternative in which the original rows and columns were identical, we obtain the same centre as follows. In coordinates about $t$, the physical difference multiset is symmetric. On the full symmetric empty square both zero diagonal labels are necessary, since otherwise the $k$ targets on that main diagonal would require $k$ distinct lines of one colour. Keep only the distinct sum labels paired with their negatives, including zero. The square is still covered, by central reflection and symmetry of the differences. At most $k-2$ sum labels remain, since their cardinality is odd and all $k$ physical sums total $2k(2k-1-2t)\ne0$. The perimeter requires $2k-2$ lines, so exactly $k-2$ remain and all $k$ differences are distinct. If $e=2k-1-2t$, the two dropped sum occurrences have mean $ke$ and lie in $[e-(2k-1),e+(2k-1)]$. Consequently $|e|=1$ since $e$ is odd and $k>2$. Since $t$ is even and $k$ odd, $t=k-1$.

## Two square-sum identities

We can now work on the physical board with both axes $[1-k,k]$ and empty coordinate set $X=H\cup L=-X$ centred at zero. On this symmetric square retain only distinct paired labels in both families. This preserves coverage: the targets with labels $(d,s),(d,-s),(-d,s),(-d,-s)$ all occur. Both families retain zero. The sum family loses at least two occurrences since its total is $2k$, and neither family has more than $k$ occurrences. The perimeter then forces exactly $k$ distinct paired differences and $k-2$ distinct paired sums. In particular all the odd labels $L$ are retained. The two discarded sum occurrences $u,v$ total $2k$ and each is at most $2k$, so both are nonnegative and
$$U=u^2+v^2\le4k^2.$$

Write $H_2,L_2$ for the square sums of the corresponding coordinate sets. Write $P,Q$ for the square sums of the retained **even** sums and the even differences, respectively. On the full square there are $k-2,k$ retained labels. On $H\times H$ there are $m-1,m+1$ even labels. All these label sets sum to zero. Apply the [saturated square identity](bichromatic-shifted-axes.md) to the two squares, reflecting one axis to place the smaller label family in the difference role. It gives
$$
 Q+L_2=\frac4{k+1}(H_2+L_2)+\frac{k}{k-2}(P+L_2),\qquad
 Q=\frac4{m+2}H_2+\frac{m+1}{m-1}P.
$$
The two orthogonal coordinate lists of the queens are both the complement of $X$ in the board axis. Put $B_2=k(2k^2+1)/3$, the square sum of that axis. The board identity gives $P+Q+2L_2+U=4(B_2-H_2-L_2)$. Eliminating $P,Q$ yields
$$
U=4B_2-\frac{6(3m+2)}{(m+1)(m+2)}H_2
         -\frac{6(2m+1)}{m+1}L_2.
\tag{2}
$$

The full perimeter is covered exactly once. Its maximum radius $a$ cannot belong to $L$, because at $(0,a)$ both retained minority diagonals would cover that boundary point. Thus $a$ is even, $a\le k-1=2m$ and $a>\max L$. For every positive $l\in L$, the target $(a,l)$ forces $a-l\in L$, since its other absolute label $a+l$ is too large. Thus the $m/2$ positive odd members of $L$ form complementary pairs about $a/2$. Their even cardinality excludes a fixed point. In each pair $(r,a-r)$ take $r<a/2$. The largest square sum is bounded by replacing $a$ by $2m$ and taking the $m/4$ smallest possible odd integers $r$, since $r^2+(2m-r)^2$ decreases on $[0,m]$. Similarly the $m/2$ positive high coordinates are distinct even integers at most $2m$. Consequently
$$
L_2\le2\sum_{j=0}^{m/4-1}\big((2j+1)^2+(2m-2j-1)^2\big)=\frac{m(19m^2-4)}{12},
\qquad
H_2\le2\sum_{j=0}^{m/2-1}(2m-2j)^2=\frac{m(m+1)(7m+2)}3.
$$
Inserting these bounds into (2) gives
$$
U-4k^2\ge
\frac{m(14m^4-57m^3-22m^2+12m+8)}{6(m+1)(m+2)}>0.
$$
Indeed $m(14m-57)>22$ for $m\ge8$. This contradicts the upper bound on $U$ and proves the theorem.


The [symbolic checker](../code/frame/check_odd_half_symmetry.py) verifies the cubic and quartic coefficient ratios, the elimination in (2), and both final inequalities using SymPy. As a separate finite check at order 98, the [peak-square verifier](../code/frame/check_q130_peak.py) also gives 13 verified DRAT proofs for the reflected axis relation and residue pattern $(13,12)$, one for each half-radius from 12 to 24. The all-order proof above is independent of this computation.

```sh
python3 code/frame/check_odd_half_symmetry.py
.venv/bin/python code/frame/check_q130_peak.py --order 98 --axes shifted
```
