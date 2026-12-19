# Guide to the Lean argument

Write $B=T_r(n)$, $N=\binom nk$, $A=\binom{n-1}{k-1}$, and $t=e(B)-e(G)$. The proof uses two different complete multipartite graphs for two different estimates. Neither graph has to contain $G$.

## 1. Control squared degrees

Set $Z(X)=\sum_v d_X(v)^2$. We need

$$
Z(B)-Z(G)\ge Ct,\qquad
C=\begin{cases}n&r=2,\\5n/4&r\ge3.\end{cases}
$$

The argument below follows page 2 of the [paper](paper/main.pdf).

**Cloning.** Maximize $Z(X)-C e(X)$ over the allowed graphs. Take nonadjacent vertices $x,y$. Make $x$ a copy of $y$ in one graph and $y$ a copy of $x$ in another. Every clique in either graph has a counterpart in $X$. The two new edge counts sum to twice the old one. For the two distinguished vertices the combined squared degrees also double. At each remaining vertex the two new degrees average to the old one. If it was adjacent to exactly one of $x,y$, its two degrees change by $+1,-1$, strictly raising the sum of their squares. Thus maximality forces nonadjacent vertices to have identical neighbourhoods. This gives a complete multipartite graph with at most $r$ parts. See [Clone.lean](Connected/Clone.lean).

**Part sizes.** Allow empty parts and choose a maximizing size vector with smallest sum of squares. A part of size $x$ contributes $x((n-x)^2-C(n-x)/2)$. For two parts $x\ge y+2$, put $h=n-x-y$. Balancing them gains $(x-y-1)(n+3h-C)$ and decreases the sum of squares. If the gain were negative, merging would gain $xy(C-n-3h)$, impossible when $y>0$. When $y=0$, merging with any other positive part also gives a strict gain. This leaves only the single-part graph, whose objective is zero. For $r=2$, the balance gain is always nonnegative. For $r\ge3$, the balanced graph has nonnegative objective by the degree square inequality and $16e(B)\ge5n^2$, which follows from the three-part edge count. See [PartMoment.lean](Connected/PartMoment.lean) and [Nonneg.lean](Connected/Nonneg.lean).

## 2. Compare connected sets for k ≥ 3

Write $m_X$ for the number of connected induced $k$-sets and $Q_X$ for the sum of their squared weights. Choose a centre $z$ with $n/2\le z\le n-1$ and all degrees of $B$ within $1/2$ of $z$. For $r=2$ take $z=n/2$. Let $L=z^2$.

At a vertex of degree $d$ a connected set must contain a neighbour. Of the $A$ possible choices through it, at least $\binom{n-1-d}{k-1}$ fail this test. In a complete multipartite graph the test suffices. Summing $d^2+L$ once per incidence gives

$$
Q_X+kL m_X\le A(Z(X)+nL)-\sum_v b(d_X(v)),
\qquad b(d)=(d^2+L)\binom{n-1-d}{k-1},
$$

with equality for $B$. See [Counts.lean](Connected/Counts.lean).

**The subtracted term is smallest at the balanced graph.** A maximum-degree vertex determines a partition into its neighbours and the remaining vertices. Recurse on its neighbours with one fewer colour, then make the remaining vertices one new part. Completing all cross edges gives a multipartite graph dominating the original degrees pointwise. Pascal's recurrence and $D(n-D)\le L$ show that $b$ is nonincreasing for degrees between zero and $n-1$. The sum therefore cannot increase at this step.

A part of size $a$ contributes $k f(a)$, where $f(a)=\binom ak((n-a)^2+L)$. For $j\ge k-2$ put $p=n-j-2$ and $v=j-k+2$. Then

$$
\frac{\Delta^2 f(j)}{\binom j{k-2}}
=p^2+L-\frac{(4p+2)v}{k-1}+\frac{2v(v-1)}{k(k-1)}.
$$

For $k=3$ substitute $L\ge(p+v+3)^2/4$ and complete a square in $p-3v/5$. For $k\ge4$ omit the last nonnegative term, use $k-1\ge3$ and complete a square in $p-v/3$. Both bounds are nonnegative. Earlier second differences vanish. Balancing now minimizes the sum. See [Domination.lean](Connected/Domination.lean), [Balance.lean](Connected/Balance.lean) and [Correction.lean](Connected/Correction.lean).

## 3. Recover the score

For any common centre $s$ the exact identity is

$$
2s F_k(X)=Q_X+s^2m_X-\sum_S (w_X(S)-s)^2.
$$

Use $s=\sqrt k\,z$. Each squared error in $B$ is at most $k/4$. The preceding estimates and $nA=kN$ give a lower bound of $kN(t-1/4)$ for $2s(F_k(B)-F_k(G))$ when $r=2$, and $kN(5t/4-1/4)$ otherwise. For $t\ge1$ each suffices since $n/2\le3(n-1)/4$.

For pairs, $m_X=e(X)$ and $Q_X=\sum_v d_X(v)^3$. Degree domination and balancing give $Q_B-Q_G\ge 2t$. When $r=2$ the balanced edge weight is constant, so the error for $B$ vanishes with that centre. When $r\ge3$, use $z\ge(4n-1)/6$ and $e(B)\le n(z+1/2)/2$ in the same square identity. See [EdgeCube.lean](Connected/EdgeCube.lean), [Edge.lean](Connected/Edge.lean), [Moment.lean](Connected/Moment.lean) and [Gap.lean](Connected/Gap.lean).

Mathlib's equality case of Turán's theorem supplies an isomorphism when $t=0$. Otherwise $t\ge1$ and the coefficient is positive. [Iso.lean](Connected/Iso.lean) transfers the conclusion to any finite vertex type.

## 4. Recover structure

At each recursive cut in the degree argument, the sum of degrees over the new part is at most the number of possible cross edges. Each internal edge consumes two of those degree units. Thus at least two cross edges are missing per internal edge. Summing over the cuts accounts for the cost of deleting all internal edges using at most $t$ deletions.

Choose a balanced colouring differing from that partition at as few vertices as possible. A swap argument shows that each changed vertex goes from a surplus class to a deficient one. Comparing the sums of squared sizes and applying Cauchy–Schwarz bounds the number of changes by $\sqrt{rt/2}$. Each change can create at most $n/r$ additional internal edges. If the final partition leaves $D$ internal edges, completing its cross edges costs $t+D$ additions besides the $D$ deletions. This gives $3t+n\sqrt{2t/r}$ edits to a balanced copy. The relative version follows from the gap and $F_k(B)\le\sqrt{k}(n-1)N$. See [Deletion.lean](Connected/Deletion.lean), [Edits.lean](Connected/Edits.lean), [Distances.lean](Connected/Distances.lean) and [Stability.lean](Connected/Stability.lean).

## 5. Two sharpness arguments from one family

Compare $K_{a,a}$ and $K_{a-1,a+1}$ with $a\ge2$ and $k=r=2$. Their edge counts differ by one. The score loss is

$$
\sqrt{2}\left[a^3-(a^2-1)\sqrt{a^2+1}\right]<\sqrt{2}(a/2+1).
$$

For any $C>1/2$, choose $a$ with $1<(C-1/2)a$. This strictly violates the proposed larger coefficient. The argument avoids an appeal to a numerical limit.

The relative loss is at most $\varepsilon=1/a^2$. If the two bipartitions differ on $j$ vertex colours, then $j(2a-j)$ pairs change adjacency. Neither identical nor fully reversed colourings can balance the unequal sides, so at least $2a-1$ edits are necessary. This implies the stated lower bound $\sqrt{\varepsilon}\,n^2/4$ for arbitrarily small positive $\varepsilon$. See [Sharp.lean](Connected/Sharp.lean), [EditsSharp.lean](Connected/EditsSharp.lean) and [SharpStability.lean](Connected/SharpStability.lean).

## 6. The sharp upper bound at each small tolerance

Fix $0\le\varepsilon\le10^{-4}$ and put $R=\sqrt{2\varepsilon-\varepsilon^2}/2$. If $t=0$, the distance is zero. Otherwise $1\le t\le2\varepsilon(n-1)^2$ gives $n\ge72$.

**Separate the costs.** The same complete multipartite graph $H$ dominates degrees and controls deletions, by [joint_partition](Connected/Deletion.lean). Put $\delta=e(B)-e(H)$. At most $t-\delta$ edges are internal. Thus reaching $H$ costs at most $3(t-\delta)$ edits. The argument in section 4 bounds the number of vertices to move using $\delta$ in place of $t$. This distinction matters because a small change in part sizes can require many edits.

**Two parts.** Let $b$ be zero for even $n$ and one for odd $n$. [TwoScore.lean](Connected/TwoScore.lean) gives $t\le n^2R^2+b/4$. For pairs, apply Cauchy–Schwarz to the sum of edge weights. For larger sets, use section 3 with centre $(1-\varepsilon)\sqrt{k}\,n/2$. This gives the quadratic expression $2\varepsilon-\varepsilon^2$. [Shifted.lean](Connected/Shifted.lean) checks that the incidence comparison is valid at this lower centre.

The parts of $H$ have sizes $\lfloor n/2\rfloor-j$ and $\lceil n/2\rceil+j$. Hence $\delta=j^2+bj$. Moving $j$ vertices to balance costs $j(n-j)$ edits by [TwoEdits.lean](Connected/TwoEdits.lean). When $j\ge1$, the term $bj$ absorbs the rounding error $b/4$, so $x=j/n\le R$ and

$$
\frac{D(G,B)}{n^2}\le3(R^2-x^2)+x(1-x)\le R(1-R).
$$

The second inequality follows from $(R-x)(1-4(R+x))\ge0$. If $j=0$, then $3t\le4n^2R^2\le n^2R(1-R)$ because $t\ge1$ and $R\le1/8$.

**Three or more parts.** At least $0.27n$ vertices lie outside any two parts during balancing. The gains in squared degrees and, for pairs, cubed degrees therefore control $\delta$ more strongly. [ManyMoments.lean](Connected/ManyMoments.lean) and [ManyScore.lean](Connected/ManyScore.lean) give $\delta\le(2/1.55)(1-1/r+1/60)^2\varepsilon n^2$. The edit estimate with this value gives at most $(6\varepsilon+0.64\sqrt{\varepsilon})n^2$ edits. [Profile.lean](Connected/Profile.lean) verifies that this suffices and combines the cases.

## 7. Sharpness at a fixed tolerance

For $n=2m$, take $k=n$, $r=2$ and $j=\lfloor nR\rfloor$. The graph $K_{m-j,m+j}$ is connected and its only contributing set is the whole vertex set. Its score ratio is $\sqrt{1-4(j/n)^2}\ge1-\varepsilon$ by [Whole.lean](Connected/Whole.lean). Every balanced colouring differs on some $q$ vertices with $j\le q\le n-j$, so at least $j(n-j)$ adjacencies change. Moving exactly $j$ vertices attains the minimum.

Given $C<R(1-R)$ and a requested minimum order, [OptimalProfile.lean](Connected/OptimalProfile.lean) chooses $m$ large enough that rounding $nR$ down still gives $j(n-j)>Cn^2$. This proves sharpness at the prescribed tolerance without changing it as the graph grows. [Profile200.lean](tests/Profile200.lean) checks the finite case $m=100$, $j=1$ independently of the general upper bound.
