# Square sums and cubic moments with one repeated central line

**Lemma.** Let $g=2q\ge6$ and let $Z$ be a set of $g$ real coordinates with nonzero mean $t$. Suppose $Z\times Z$ is covered by $g-1$ difference occurrences $D$ and $g$ sum occurrences $S$, where both multisets are symmetric about zero. Then
$$
 \sum_{s\in S}s^2=\frac43g(g^2-1)t^2,\qquad
 \sum_{z\in Z}(z-t)^3=0.
$$
In coordinates centred at $t$, the augmented sum multiset $(S-2t)\mathbin{\dot\cup}\{2gt\}$ has zero first and third power sums.

**Proof.** Divide all coordinates and labels by $t$, so that the axis mean is one. Translate both axes by $-1$ and call the resulting set $X$. Write $D_i,S_i$ for the coefficients $i$ places below the leading terms of the original monic difference and sum polynomials, respectively. Both polynomials have zero coefficients at odd depths, and $D_0=S_0=1$. The translated differences are unchanged. For the translated sums the coefficient is
$$G_s=\sum_{i=0}^s\binom{g-i}{s-i}2^{s-i}S_i,$$
since their root polynomial is the original sum polynomial evaluated at $T+2$. Let $H_i=[w^i]\prod_{x\in X}(1-wx)^{-1}$, so $H_0=1$ and $H_1=0$.

For $2\le r\le6$ and $0\le a\le r-1$ the following expression vanishes:
$$
 E_{r,a}=\frac{1}{(-1)^q\binom{2q}{q}}
 \sum_{i+j+d+s=r}H_iH_jD_dG_s
 [w^{g-1-a+i}](1-w)^{g-1-d}(1+w)^{g-s}.                     \tag{1}
$$
Omit indices beyond the degree of their root polynomial. Indeed, multiply the diagonal covering polynomial by $x^a y^{r-1-a}$ and take the coefficient of $x^{g-1}y^{g-1}$ after reduction by the two axis polynomials. This gives zero on account of coverage. The single-axis functional on degree $g-1+i$ gives $H_i$, yielding (1).

Set $V=3S_2+16q^3-4q$. Use the following equations successively to solve for the listed quantities, substituting each result in the later equations. The last column is the coefficient of the quantity being eliminated after all preceding substitutions.

| Equation | Quantity | Coefficient |
|---|---|---:|
| $E_{2,0}$ | $D_2$ | $-q/(2(2q-1))$ |
| $E_{3,0}$ | $H_3$ | $-q/(q+1)$ |
| $E_{4,1}$ | $H_4$ | $-q/(q+1)$ |
| $E_{4,0}$ | $D_4$ | $q/((2q-3)(2q-1))$ |
| $E_{5,0}$ | $H_5$ | $-3q/((q+1)(q+2))$ |
| $E_{5,1}$ | $S_4$ | $-10q(2q+1)/(3(2q-3)(2q-1))$ |

All six coefficients are nonzero for $q\ge3$. The second equation gives $H_3=-2(q+1)V/(3(2q-1))$. With the six substitutions, binomial expansion of (1) gives
$$
 (q-1)(2q-1)(E_{6,0}-E_{6,1})+2(2q^2-5q-6)E_{6,2}
 =-\frac{16q}{(2q-1)^2}V^2.                                  \tag{2}
$$
The [exact checker](../code/frame/check_even_square_one_repeat.py) builds (1) in the rational function field in $q$, verifies the six coefficients and checks both the displayed cubic expression and (2). For $g=6$ the absent coefficient $D_6$ can be set to zero before the final combination. The checker also verifies every coefficient that occurs at this endpoint by ordinary binomial expansion. It is run from the repository root with `python3 code/frame/check_even_square_one_repeat.py` using SymPy.

Thus $V=H_3=0$. Since $X$ and $S$ both sum to zero, $3H_3=\sum_{x\in X}x^3$ and $S_2=-\tfrac12\sum_{s\in S}s^2$. Restoring the scale yields the two claims. Finally the new sum label $2gt$ cancels the sum of the members of $S-2t$. Its enlarged third power sum is
$$-6t\sum_{s\in S}s^2-8gt^3+(2gt)^3=0,$$
using the symmetry of $S$ and its square sum just proved. $\square$
