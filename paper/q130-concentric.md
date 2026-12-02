# Two concentric residue grids at order 130

**Proposition.** A bichromatic dominating set of 65 queens on the $130$-board cannot have the residue counts $(d_0,s_0)=(15,18)$ of the [order-130 reduction](q130-square-profile.md). The [17-element residue-grid argument](q130-peak.md) treats the other possibility, $(17,16)$.

In the coordinates of that reduction, let $C_i,R_i$ be the empty column and row indices in residue $i$ modulo four. Each of $C_1,R_1,C_3,R_3$ has size 16. Points of both $C_1\times R_1$ and $C_3\times R_3$ require difference labels in residue zero or sum labels in residue two. There are 15 occurrences in each of these two families. The following observation determines their geometry.

## Two grids covered with equality

**Lemma.** Suppose two Cartesian grids, each with $m\ge2$ distinct column coordinates and $m$ distinct row coordinates, are covered by the same $m-1$ difference and $m-1$ sum lines. Repeated lines may be counted in the hypothesis. If the two grids have different spans, then after translating their common centre to zero the two line families have the same centrally symmetric label set. Each grid has identical, centrally symmetric column and row coordinate sets.

**Proof.** Each grid bounds a square. If it were wider than high, its two extreme columns would need $2m$ separate lines. Transposition excludes a greater height. Its $4m-4$ boundary targets exhaust the capacity of the $2m-2$ lines, so every occurrence has two boundary targets, each covered once. In particular the lines are distinct in each family. A tangent line at a corner could cover only that point. Hence both corner-to-corner lines belong to the cover.

Relative to the centre of one square, let $d_+,d_-,s_+,s_-$ count positive and negative noncentral labels. The top and right open sides respectively give $d_++s_+=m-2$ and $d_-+s_+=m-2$. The left side gives $d_++s_-=m-2$. Thus each of $d_+,d_-,s_+,s_-$ equals $(m-2)/2$. The centre difference and sum are the unique median labels of their families, the same for the two squares. Together they determine their common centre.

Write $A>B$ for the two radii about that centre. Each noncentral line has one hit on a horizontal open side of each square. Join the abscissae of these two hits, using separate copies of the real line for the two squares. Their difference is $A-B$ or $B-A$. The simple graph of all such possible edges has no cycle. From any vertex, a walk without backtracking must continue by steps of the same sign and size $A-B$. Each interior abscissa of either grid has degree two when edges are counted with multiplicity, from its top and bottom targets. A finite connected component must therefore consist of a single doubled edge, since any endpoint in the underlying path exhausts its neighbor's degree.

For a positive difference label $d$, the associated edge is $(A-d,B-d)$, from the top sides. The other copy of that edge must come from the bottom sides. Its two abscissae have the same difference $A-B$, so it is a sum line, with label $-d$. A negative difference label gives the same conclusion after rotation by $180$ degrees. Hence the sum-label set is the negative of the difference-label set. Transposing the grids negates differences and preserves sums. Applying the same argument now identifies the two original sets. They are therefore equal and centrally symmetric. If their positive labels form $K$, the abscissae of the outer grid are $\{\pm A\}\cup\{\pm(A-u):u\in K\}$, and the same formula gives its ordinates. Replacing $A$ by $B$ gives the second grid. This proves the lemma.

For the two residue grids, both radii are even integers since the endpoints on each axis agree modulo four. Their centres agree by the median argument. Their endpoints lie in different residue classes, so their radii differ by two modulo four. The lemma applies. In centred coordinates the low empty indices are even, the high empty indices are odd, and the core of 15 labels in each diagonal family consists of multiples of four. All other majority labels are two modulo four.

## Enumerating the possible low coordinates

Write the two radii as $2a>2b$. Each of $a,b$ belongs to $[15,32]$, since 16 indices in one residue span at least 60 and the board span is 129. Their parities differ. Write $4K$ for the seven positive core labels. At radius $2a$, each of the seven positive interior coordinates has the form $2(a-2i)$ with $1\le i<a/2$. Its boundary hits give the choice $i\in K$ or $a-i\in K$. The seven choices use different labels. For distinct choices $i<j$, the point $(2(a-2i),2(a-2j))$ requires $j-i\in K$ or $a-i-j\in K$. Conversely these conditions test all points, by sign symmetry and the central lines. The same $K$ must work for both radii.

The checker finds 117 triples $(a,b,K)$. Two matching bounds reduce them to 39.

1. Of the 33 majority queens, 16 have both centred coordinates odd and 17 have both even. Each odd/odd queen uses exactly one core label. Each even/even queen uses zero or two. The 30 core occurrences therefore require seven queens at intersections of two core lines. Their row and column coordinates must avoid the two low empty sets and be distinct on each axis. The bipartite graph of admissible column-row pairs needs a matching of size at least seven.
2. Let $U,V$ denote the two coordinate sets at radii $2a,2b$. For every target in $(U\times V)\cup(V\times U)$, join its difference and sum labels by an edge. Its possible labels are all two modulo four, with just 18 occurrences available in each family. A matching of size 37 excludes the shape.

## Checking the remaining placements

The minority has 32 queens. Its 32 occurrences in each diagonal family are distinct. To see this, consider the grid of 33 high empty columns and 32 low empty rows. If its row span exceeds its column span, the two extreme rows need 66 distinct labels. If the spans are equal, only the two corner-to-corner lines can hit both extreme rows, so at least 64 distinct labels are needed. If the column span is larger, the two extreme columns need 64 distinct labels. Thus every one of the 64 minority occurrences gives a different line within its family.

For each of the 39 shapes, the checker constructs a SAT formula with queen variables at possible board positions. The low coordinates, their core differences and their core sums are fixed. Each axis has a Boolean variable for each possible high empty coordinate and one selector for each translation of the board. An axis containing $\pm2a$ can use only coordinates in $[-(129-2a),129-2a]$. Independent axis reflections preserve the low sets, the common symmetric core and the remaining diagonal budgets. On each axis we may thus take the board start $s$ in $[-64,-2a]$.

The constraints select 33 high coordinates per axis, at least 16 in each odd residue. These counts follow from the empty-axis signatures before translation or reflection. The fixed low coordinates hold no queen. At each other coordinate, exactly one of its queen variables or its high empty-line indicator must hold if it lies on the selected board, and all must be false otherwise. Each diagonal indicator is the disjunction of its incident queen variables. Every core label must occur exactly once, and every other occupied majority label has residue two, with at most 18 distinct in each family. Minority labels have at most 16 in each odd residue of each family and at most one queen per line. Finally each combination of an empty row and empty column requires its difference or its sum indicator. Every hypothetical placement induces a satisfying assignment.

From the repository root, the geometric census uses only Python's standard library. The certificate replay additionally uses the repository's PySAT environment and the CaDiCaL and DRAT-trim binaries built by `scripts/get_tools.sh`.

```sh
python3 code/frame/check_q130_concentric.py
.venv/bin/python code/frame/check_q130_concentric.py --certify
```

All 39 formulas were unsatisfiable, and all 39 proofs passed DRAT-trim. The [checker](../code/frame/check_q130_concentric.py) builds a fresh formula and proof for each shape and checks each proof against its formula.
