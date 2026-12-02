# Four residue-count patterns at orders $16l+2$

Let $n=16l+2$, $l\ge2$, and put $h=2l$, $m=2h$ and $k=2m+1$. Suppose $k$ queens of both colours dominate the board. Reflect the axes independently so that the larger parity class of empty rows and columns in each case is even in board coordinates $0,\ldots,n-1$. The [odd-half reduction](bichromatic-odd-half-frames.md) gives $m+1$ high (even) and $m$ low (odd) empty coordinates on each axis. The minority has $m$ queens, the majority $m+1$, and each occupied row and column occurs once.

Write $c_i,r_i,d_i,s_i$ for counts modulo four of empty columns, empty rows, queen difference occurrences and queen sum occurrences. The only possible counts satisfy
$$c_1=c_3=r_1=r_3=d_1=d_3=s_1=s_3=h.$$
The following pairs in each column of the table can be combined. The complementary even counts are determined by the totals $2h+1$.

| Parity of $l$ | $(c_0-h,r_0-h)$ | $(d_0-h,s_0-h)$ |
|---|---|---|
| Even | $(0,0)$ or $(1,1)$ | $(-1,2)$ or $(1,0)$ |
| Odd | $(0,1)$ or $(1,0)$ | $(0,1)$ or $(2,-1)$ |

## A fixed enumeration for all orders

Each axis has counts $(h+a,h+b,h+1-a,h-b)$ with $-1\le a\le2$, $-1\le b\le1$. The [minority perimeter calculation](q130-square-profile.md) applies with $2h+1$ high coordinates and $2h$ low coordinates. If both axes in a high-by-low grid are confined to single residues there are at most $3h$ useful occurrences from its two $h$-queen parity blocks, against a perimeter lower bound $4h-1$. If just one axis is confined to a single residue, the two disjoint label pools together need at least $6h-3$ occurrences, exceeding $4h$. Thus all residue grids are nonempty. The sum of the two maximum perimeter requirements is at least $4h-3$ plus the larger of the two within-parity imbalances. This gives the claimed ranges.

On any residue cell with $c,r$ empty coordinates and $d,s$ available occurrences one needs $d+s\ge c+r-2$. At equality the coefficient of $z^{c-1}$ in $(1-z)^d(1+z)^s$ must vanish. Equivalently, by the binomial duality in the [balanced-colour argument](bichromatic-balanced-colours.md), the coefficient at $d$ in $(1-z)^{c-1}(1+z)^{r-1}$ must vanish. These tests depend only on the offsets of the four counts from $h$. To see this put $p=\min(c,r)-1$ and expand $(1-z^2)^p(1\pm z)^{|c-r|}$, allowing reversal of signs of alternate coefficients. The criterion for a zero is as follows.

* For equal sides, $d$ must be odd.
* For sides differing by one, there is no zero coefficient.
* For sides differing by two, a zero occurs precisely when $d=s$ and $d$ is even. The even coefficients are differences of consecutive binomial coefficients, and the odd coefficients are nonzero.
* For sides differing by three, the two sizes must be $h-1$ and $h+2$, so $p=h-2$ is even. For $d=2j$ or $2j+1$ a zero would require $4j=p+1$ or $4j=3(p+1)$, respectively. Both right sides are odd.

To bound the label search, every useful pool on a cell needs at least $2h-4$ occurrences. In a colour of size $2h+u$, $u=0$ or $1$, write its two difference counts as $h+v,h+u-v$ and its two sum counts as $h+w,h+u-w$. All four pairings occur. Adding the two bounds involving $h+v$ gives $2v+u\ge-8$; applying the same argument to its complement and to the sums puts $v,w$ in $[-5,6]$.

The [checker](../code/frame/check_odd_half_quarters.py) enumerates these offsets. On the minority cells the tests force the odd counts displayed above. Both mixed queen parity blocks therefore have $h$ queens with $l$ on the main diagonal of their $2$-by-$2$ residue table. The other two blocks have sizes $h$ (even/even) and $h+1$ (odd/odd). If $d_0=h+v,s_0=h+w$, their main-diagonal counts are $(h+v+w-1)/2$ and $d_0-(h+v+w-1)/2$, respectively. In a block with total $N$, first column and row counts $x,y$, and main-diagonal sum $q$, integrality of the corner requires $x+y+q-N$ even. The full margins are the numbers of board coordinates in each residue less the corresponding empty counts. Finally the minority coordinate sum on each axis equals the low empty sum, which is $0$ modulo four. The checker enumerates the parities of the four free block margins and imposes these equalities. All resulting tests depend only on $l\bmod2$; representatives $l=2,3$ prove the table. No bound on board order is used.

## Consequence at orders $18$ modulo $32$

Suppose $l$ is odd. On each axis let $E_i$ be the sum of all empty coordinates in original board coordinates, and put $W=k(2k-1)$. Since the two high counts of residue two have opposite parity, while each low sum is zero modulo four, $E_x-E_y\equiv2\pmod4$. The [moment calculation](bichromatic-odd-half-frames.md) uses $h_i$ for the high sum relative to the minority mean and $a_i$ for the majority queen sum relative to that same mean. Its $d_i=a_i-h_i$ equals $W-2E_i$ in raw board coordinates: subtracting the sums of all empty and all occupied indices cancels the translation, and the centred low and minority sums are both zero. Thus $d_x\ne d_y$. Both are congruent to the same odd $W$ modulo four, so $d_x\ne-d_y$ as well. Since $d_x^2-h_x^2=d_y^2-h_y^2$, only the branch $|h_x|\ne|h_y|$ is possible here. The [fifth-moment and board-square calculation](bichromatic-odd-half-frames.md) excludes that branch, settling the conjecture on this progression; order 18 follows from the known small-board classification.
