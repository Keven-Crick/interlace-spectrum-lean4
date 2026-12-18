# The largest missing value below one third

Write $q=q_G(1)$, $J_n=(2^n-(-1)^n)/3$ and $b_n=\lfloor 2^n/3\rfloor$.

**Additional theorem.** For $n\ge8$ the largest positive integer below $2^n/3$ absent from the graph spectrum is
$$
J_n-2=
\begin{cases}
b_n-2 & n\text{ even},\\
b_n-1 & n\text{ odd}.
\end{cases}
$$
All integers strictly between that hole and $2^n/3$ occur even for circle graphs. For odd $n\ge9$ the value immediately below the hole also occurs for a circle graph. For $2\le n\le7$ every integer from 1 to $b_n$ occurs for a simple graph.

This sharpens the largest-below-threshold result of Li and Yan, arXiv:2612.28130v1, Corollary 12. Priority has not been assessed.

## Why the first hole occurs

Suppose $q=J_n-2$. This number is odd. The averaging formula expresses $q$ as a sum of $2^{n-r}$ odd counts of nonsingular diagonal completions, where $r$ is the binary rank of $I+A(G)$. Consequently $r=n$ and $q=N(H)$ for one even graph $H$.

When $N(H)=J_n-2$, exactly one diagonal completion $M$ has nullity at least three. Here is the induction behind this refinement. At a chosen edge, the one-vertex pivot and two possible two-vertex pivots partition all completions into three classes. Schur elimination preserves nullity. The children are even, and the Jacobsthal recurrence makes the three nonnegative even deficits add to two. Exactly one child has deficit two and the others are maximal. The base graph without edges has $N=1$ and can have deficit two only at order three, where only the zero matrix has nullity three. The same induction with deficit zero excludes all large kernels at equality. This is the content used from `ABS.Degree.unique`.

Choose an embedded binary three-dimensional space $W\subseteq\ker M$. Each vertex restricts to a linear functional on $W$. No such functional is zero, since toggling that diagonal entry would leave $W$ in the kernel. Suppose vertices $i,j$ have the same functional.

1. Every vector in $\ker M$ must agree at $i,j$. Otherwise take $x$ in the kernel with $x_i=1,x_j=0$, interchanging the two indices if necessary. Then $w\mapsto w+w_i x$ embeds $W$ into the kernel with coordinate $i$ identically zero. Injectivity follows by inspecting coordinate $j$. This permits a forbidden single toggle.
2. Thus $e_i+e_j$ annihilates the kernel. Symmetry and finite linear duality give $Mx=e_i+e_j$. Evenness of the off-diagonal graph implies $M\mathbf{1}=\operatorname{diag}M$, so $x_i+x_j=x^TMx=\mathbf{1}^TMx=0$. By adding a member of $W$ if needed we can set $x_i=x_j=0$.
3. Toggle both diagonal entries. The map $w\mapsto w+w_i x$ embeds $W$ in the new kernel. Its coordinate $i$ is unchanged and $Mx=e_i+e_j$ cancels the effect of the two toggles. This again contradicts uniqueness.

There are only seven nonzero functionals, so $n\le7$. This is the contradiction in `ABS.Gap.order_bound`, `completion_gap` and `graph_gap`. The proof of finite duality in the same development uses induction on the number of row constraints. The equivalence `size_iff` converts five distinct binary kernel vectors into a linearly independent triple and conversely.

For $n\ge8$ even, circle witnesses of even ranks $n,n-2$ realize $b_n,b_n-1$. For odd $n\ge9$, even ranks $n-1,n-3$ realize $b_n,b_n-2$. The all-order Lean conclusions are `ABS.Gap.first_hole`, `hole_index` and `below_hole_odd`. They use the same `ABS.Realized` predicate as Theorem 2.

## Finite verification

The Python sweep starts with the empty graph and adds each possible neighborhood for one new vertex. It sorts vertex blocks by degree, tries every permutation within blocks and keeps the least tuple of adjacency rows. This canonical form is exact because isomorphisms preserve degrees. Every graph arises by deleting and reinserting one vertex. Each graph in `graphs.csv` has a list of decimal row masks, with vertex zero at the least significant bit. The last column gives coefficients of $q_G(1+t)$ from degree zero upwards.

| $n$ | Graphs up to isomorphism | Values strictly below $2^n/3$ | Remaining values |
|---|---:|---|---|
| 1 | 1 | none | 1 |
| 2 | 2 | 1 | 2 |
| 3 | 4 | 1–2 | 3, 4 |
| 4 | 11 | 1–5 | 6, 8 |
| 5 | 34 | 1–10 | 11, 12, 16 |
| 6 | 156 | 1–21 | 22, 24, 32 |
| 7 | 1,044 | 1–42 | 43, 44, 48, 64 |

A supplementary pass extends all seven-vertex representatives in 128 ways each. The 133,632 resulting graphs can repeat. Their order-eight subthreshold spectrum omits only 83. This pass is a check on the proof, and makes no claim to have counted order-eight isomorphism classes.

For each subset at orders through seven, binary elimination is checked against two determinant routines. For a symmetric zero-diagonal matrix over the binary field, inverse permutations cancel in the determinant expansion except for involutions without fixed points. The determinant is therefore the parity of perfect matchings. The first routine chooses the lowest vertex and recurses on each possible mate. The packed routine processes one new highest vertex $i$ at a time. Bit $S$ of its word stores the old parity on $S$. For each earlier neighbor $j$, keep old subsets lacking $j$ and shift their bits by $2^i+2^j$ before XOR. The integer mask $(2^{2^i}-1)/(2^{2^j}+1)$ keeps exactly those positions, by the geometric-series expansion into alternating runs of $2^j$ ones and zeros.

The Lean theorem `ABS.Finite.initial_segment` verifies 81 explicit witnesses directly in the `ABS.Realized` predicate of Theorem 2. For each subset $X$, Lean forms one XOR sum of adjacency rows per binary coefficient vector on $X$. Masking those sums down to $X$ and counting zeros gives the restricted kernel size by symmetry. Theorems `ABS.Finite.count_eq`, `eval_eq` and `regularCount_eq` prove that this computation agrees with the general definitions. The Python census cross-checks these results independently. Neither calculation is a hypothesis of the all-order non-realizability theorem.

For $C_5$ the nullity distribution on the 32 principal subsets is $(11,16,5,0,0,0)$. Substitution gives $q_{C_5}(x)=6x+5x^2$. If $C_5$ came from replacing each vertex of a path with at most four vertices by a clique, its closed-neighborhood incidence would factor through four labels, whereas all five rows differ. These are `ABS.Finite.c5_data`, `cycle_eval`, `c5_polynomial` and `c5_obstruction`.
