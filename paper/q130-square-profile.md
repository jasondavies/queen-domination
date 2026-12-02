# The square parity grid at order 130

**Proposition.** In a bichromatic dominating set of 65 queens on $Q_{130}$, the numbers of empty columns of the two parities are 33 and 32, and the same is true of the rows.

The [parity-grid argument](bichromatic-half-bound-mod16.md) leaves two possibilities, $(33,32)$ and $(34,31)$, with the same choice on both axes. We exclude the latter. An [all-order proof](bichromatic-odd-half-frames.md) also excludes this profile independently of the matching count. The reduction below also applies at orders $n\equiv2\pmod{16}$ with $n\ge82$. Its final matching count is finite and depends on $n$.

## The distinguished square

Put $n=4m+2$ and $k=2m+1$. At order 130, $m=32$. Suppose the empty coordinates of the two parities on each axis number $m+2$ and $m-1$. Call the corresponding sets $C_H,C_L$ on the column axis and $R_H,R_L$ on the row axis. The parity-grid argument gives $k$ distinct occupied rows and $k$ distinct occupied columns. The majority colour has $m+1$ queens and covers $C_H\times R_H$ and $C_L\times R_L$ diagonally. The other $m$ queens cover the two cross grids diagonally.

The extremes of $C_H\times R_H$ bound a square. If the column span exceeded the row span, its two extreme columns would require $2(m+2)$ distinct diagonals. Only $2(m+1)$ are available. Transposition excludes a larger row span. The square has $4(m+1)$ boundary targets, and each diagonal meets at most two. Thus every majority queen covers four distinct boundary targets, each covered once. The frame centre has integer coordinates because the extremes on each axis have the same parity.

Use this centre as origin. The frame is square and lossless, and the number $m+1$ of queens of its colour is odd. Neuhaus's Lemmas 4.13, 4.15 and 4.18 therefore apply at $n\ge96$. The first and last give, for some positive $b$,
$$C_H=R_H=H_b=\{\pm(b+2j):0\le j\le m/2\}.$$
The edge spacing in Neuhaus's notation is two; $b$ denotes the innermost positive coordinate. Lemma 4.15 supplies all difference labels and all sum labels $0,\pm2,\ldots,\pm(m-2)$. [Neuhaus, Chapter 4, in particular Lemma 4.18 on printed p. 86](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=98)

On either axis the majority and minority have mean coordinate zero. Indeed, the grid inequality $\lceil c/2\rceil+\lceil r/2\rceil\le g+1$ is sharp for the majority grid $H_b\times H_b$ and both minority grids $H_b\times R_L$ and $C_L\times H_b$. Since $|H_b|$ is even, the mean identity identifies the appropriate queen mean with that of $H_b$. [Grid inequality and mean identity](bichromatic-half-bound-mod16.md)

Consequently, on an axis whose board indices start at $s$, the sum of the low empty coordinates is the sum of all board coordinates,
$$k(2s+2k-1).$$
All occupied coordinates occur once and sum to zero, and the high empty ones also sum to zero. This total is odd. The low empty coordinates thus have odd parity, making $b$ even. Since both $\pm(b+m)$ fit on a board of width $4m+1$, it suffices to take $2\le b\le m$.

At order 82 the same spacing conclusion follows from the earlier alternatives in Neuhaus's Lemmas 4.14, 4.15 and 4.17, valid from order 74. Here $m=20$. In every configuration other than the two reflected spacing-two runs, the 21 majority queens occupy at least 19 distinct multiples of six in each diagonal family. The 22 high coordinates on each axis avoid multiples of three and split equally between the other two residues of their parity modulo six. The symmetry of the high sets already follows from Lemma 4.13, so the mean argument above still makes the low coordinates odd. [Neuhaus, printed pp. 85–86](https://kups.ub.uni-koeln.de/2916/1/diss__stefan_neuhaus.pdf#page=97)

At least 17 majority queens have both coordinates divisible by three. If a column divisible by three were empty, it would be low. Its intersections with the 19 low empty rows require majority coverage. The majority diagonals labelled by multiples of six meet this column in a single row residue modulo six, covering at most $\lceil82/6\rceil=14$ targets. The other diagonals cover at most four more. Thus every such column is occupied, and the same holds for rows. Write $D_i,S_i$ for counts of the minority's distinct difference and sum labels in residue $i$ modulo six. A queen contributing both labels in residue three has both coordinates divisible by three. There are at most $\lceil82/3\rceil=28$ such columns, each occupied once, and at least 17 are occupied by majority queens. Hence $D_3+S_3\le20+28-17=31$.

There are 11 high empty columns in each residue 2 and 4. The low row residues 1 and 5 have counts $r_1+r_5=19$, with each count at least five. Perimeter coverage of the four resulting cross grids requires
$$D_5+S_3\ge11+r_1-2,\quad D_3+S_1\ge11+r_5-2,\quad
  D_3+S_5\ge11+r_1-2,\quad D_1+S_3\ge11+r_5-2.$$
Adding gives $\sum_i(D_i+S_i)+D_3+S_3\ge74$, while $\sum_i(D_i+S_i)\le40$. Thus $D_3+S_3\ge34$, contradicting the upper bound. At order 82 the two reflected runs and their core diagonal labels therefore also follow.

## Two possible sets of majority diagonals

Exactly two further distinct labels are available in each majority family beyond the $m-1$ known labels. Write $e=m+2b$. At targets where the two absolute coordinates are $b$ and $b+m$, the required difference/sum pairs comprise all of
$$\{\pm m\}\times\{\pm e\}\quad\text{and}\quad
  \{\pm e\}\times\{\pm m\}.$$
Hitting all four pairs of either product requires both differences or both sums. The budgets therefore force the same choice of outer labels in both families. The resulting full label set in each family is
$$L=\{0,\pm2,\ldots,\pm(m-2)\}\cup\{\pm u\},
  \qquad u\in\{m,m+2b\}.$$

## Finite reduction to matchings

For every value of $b$ and each of the two choices of $L$, the checker implements the following bounds.

1. Every low coordinate has positive odd absolute value at most $n-1-(b+m)$, since the board also contains $\pm(b+m)$. Let $P$ be these possible radii. For $x\in P$ put $N(x)=\{y\in P: |x-y|\in L\text{ or }x+y\in L\}$. The low empty grid requires $Y\subseteq N(x)$ for every low column radius $x$ and every low row radius $y\in Y$. Its two radius sets each have size at least $m/2$ because each axis has $m-1$ low coordinates.
2. Enumerate every intersection $B$ of sets $N(x)$ having at least $m/2$ elements, then form $A=\{x:B\subseteq N(x)\}$. Retain pairs with $|A|\ge m/2$. Any admissible pair of radius sets is contained in such an $A\times B$: take the intersection over its actual column radii. The relation is symmetric, and $B=\bigcap_{x\in A}N(x)$ for each retained intersection. Thus the transposed pair occurs as well.
3. On each axis choose $m-1$ signed coordinates from $\{\pm r:r\in A\}$ or $\{\pm r:r\in B\}$. Their sum $T$ determines the board translation $s=(T/k-2k+1)/2$. Independent reflections permit $T>0$ on each axis. Require $T\equiv k\pmod{2k}$ and check that all chosen coordinates and $H_b$ fit. The low span must be strictly smaller than the span of $H_b$: its two extreme lines contain $2(m+2)$ cross-grid targets. If their separation equals or exceeds the high span, at most two diagonals can each meet both lines at target points, requiring at least $2(m+2)-2>2m$ distinct diagonals.
4. For each target $(x,y)$ in the cross grids add an edge between its difference $y-x$ and sum $y+x$. Each edge of a matching needs a different occupied label. The minority queens have at most $2m$ labels in total, so a matching of $2m+1$ edges excludes the pair of axes. The checker applies this test first to each cross grid alone, and then to their union. Testing either axis alone against $H_b$ is valid by transposition, which negates the difference labels and preserves the sums.

At $n=130$, after transposition and independent reflections, 21 pairs (counted over the bounds $A,B$ and all offsets) reach the joint test for $u=m$. One pair reaches it at each even offset, with a second pair at offsets $12,14,16,18,20$. No pairs reach it for $u=m+2b$. Every one of the 21 joint graphs contains a matching of 65 edges. This proves the proposition.

Run the [standalone checker](../code/frame/check_q130_square_profile.py) from the repository root.

```sh
python3 code/frame/check_q130_square_profile.py
```

With `--order` set to 82, 98, 114, 146, 162, 178 or 194, the same test also gives zero surviving pairs. Together with order 130 this excludes the square profile at every order congruent to 2 modulo 16 from 82 through 194.

## Residues of the remaining profile at 130

Index the board from 0 to 129 and reflect each axis if necessary to put the 33 high empty lines on even indices. Write $c_i,r_i$ for the counts of empty columns and rows, and $d_i,s_i$ for the counts of queen difference and sum **occurrences**, in residue $i$ modulo four. The parity-grid argument gives 16 minority queens in each of the even/odd and odd/even coordinate classes. The majority occupies 16 even/even and 17 odd/odd positions. We obtain
$$
(c_0,c_1,c_2,c_3)=(r_0,r_1,r_2,r_3)\in\{(16,16,17,16),(17,16,16,16)\},
\qquad d_1=s_1=d_3=s_3=16.
$$
The only remaining majority counts are $(d_0,s_0)=(15,18)$ and $(17,16)$. The complementary counts are $d_2=33-d_0$ and $s_2=33-s_0$.

To bound the enumeration, first consider a grid of 33 high columns and 32 low rows. If all its columns and rows each have a single residue modulo four, it requires at least $33+32-2=63$ diagonal occurrences in the two corresponding residue classes. The 16 minority queens of the same coordinate parity class as the target each contribute at most two such labels, and the other 16 each contribute at most one, giving at most 48. If the columns have one residue and the rows have both possible residues, their two grids require in total at least $(33+r_1-2)+(33+r_3-2)=94$ occurrences from disjoint pairs of label classes. Only 64 exist. This bound is still necessary for a single row, since every diagonal meets it at most once. The same count excludes an unsplit row residue when the columns split. Thus all four residue grids are nonempty. The transposed argument treats the other minority grid.

For the $33$-by-$32$ grid the available diagonal counts are $d_1+s_1$ and $d_3+s_3$. Each covers two opposite residue grids. Adding the larger perimeter requirement from each pair gives
$$64\ \ge\ 33+32-4+\max(|c_0-c_2|,|r_1-r_3|).$$
Indeed, the sum of the two maxima of $c_i+r_j$ is $33+32+(|u+v|+|u-v|)/2$ for $u=c_0-c_2$, $v=r_1-r_3$. Thus on each axis the 33 high indices split with imbalance at most three, and the 32 low indices with imbalance at most two.

For each of the resulting pairs of axis counts, the checker first enumerates both minority label counts from 0 to 32. A target residue grid $i,j$ has $d=d_{j-i}$ differences and $s=s_{j+i}$ sums. It requires $d+s\ge c_i+r_j-2$, and at equality the coefficient of $t^{c_i-1}$ in $(1-t)^d(1+t)^s$ must vanish. This applies to repeated occurrences as well, since the product of their linear factors still vanishes on the grid. These tests force $c_1=r_1=16$ and $d_1=s_1=16$. Repeat the tests for all majority counts $d_0,s_0$ from 0 to 33. [Perimeter-tight coefficient test, Lemma 9](queen-domination-half-bound.tex#L601)

Finally the checker counts queens by position residues in a $4$-by-$4$ table. Each of its four coordinate parity blocks is a $2$-by-$2$ table, with its two available residues in increasing order. If $a,b$ are the sums on the main diagonals of the even/even and odd/odd blocks, then $d_0=a+b$ and $s_0=a+17-b$. In the two mixed blocks each main-diagonal sum must be eight by $d_1=s_1=16$ and their block totals of 16. Enumerate the first row and column margins of each block consistently with the occupied-coordinate counts. All entries are determined by the margins, block total, and main-diagonal sum. The mean identity gives one more necessary test on each axis: the sum of the minority coordinates equals the sum of the 32 low empty coordinates, which is $16\cdot1+16\cdot3=0\pmod4$. Testing these conditions gives the four count signatures above. The [concentric-square argument](q130-concentric.md) excludes the first majority pattern and the [17-element square argument](q130-peak.md) excludes the second. Thus every dominating set of 65 queens at order 130 is monochromatic. The [all-order quarter counts](bichromatic-odd-half-quarters.md) recover this table as a special case.

```sh
python3 code/frame/check_q130_square_profile.py --quarter-counts
```
