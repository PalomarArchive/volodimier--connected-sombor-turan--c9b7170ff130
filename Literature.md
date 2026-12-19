# Related results and scope of the search

**19 December 2026.** The search identified no earlier statement combining the same connected induced set score, every admissible set size and clique limit, the sharp uniform loss coefficient and the exact edit bound at each small tolerance. The search also found no earlier proof of the exact uniform stability formula on its own. This is a limited search result. It establishes no priority for either the definition or the theorem.

The comparison uses three features of the [definition](Challenge.lean). Each unordered set contributes once. Connectivity refers to the induced graph. The degrees inside the square root come from the full graph. The [paper](paper/main.pdf) proves the result independently of the earlier Sombor inequalities.

## Overlapping cases

| Scope | Prior work and relation to this project |
|---|---|
| $k=2$ | [Gutman](https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_11-16.pdf) introduced the ordinary Sombor index. [Wali and Guji, Theorem 3](https://doi.org/10.3390/axioms13010066) state the balanced maximum for connected graphs of given clique number. Here the clique number is bounded above and the score loss is quantified. |
| $k=r=2$ | [Gerbner, Theorem 1.5 and Lemma 1.6](https://doi.org/10.1016/j.dam.2024.10.008) treats monotone degree sums over edges in triangle-free graphs. This gives a complete bipartite maximizer and qualitative stability toward some complete bipartite graph. Our edit target has balanced parts. |
| $k=3$ | [Sultan, Shaveisi and Edalatzadeh](https://doi.org/10.46793/match.97-3.18026) introduced the triplet index. [Ding, Zuo and Jahanbani](https://doi.org/10.46793/match.98-1.46726) discuss the unrestricted maximum in Proposition 5 and the connected triangle-free problem in Conjecture 2. Both papers were accessible online in 2026 with 2027 issue dates. |
| $k=3$, $r=2$ | [Pengcheng Zhou, v1.0.1](https://github.com/meanpickle/triplet-sombor-conjecture-lean4/blob/v1.0.1/lean_tso/TripletSombor/Extremal.lean#L617-L621) and [Zachary J. Lewis, Theorem 2](https://github.com/ZachL111/open-conjectures-public/tree/v2026.12.16/problems/graph-hunt-2/triplet-sombor) give Lean proofs for triangle-free competitors, including disconnected graphs. Their stated ranges begin at three and four vertices respectively. |
| $k=3$, every $r$ | The [earlier triplet project](https://github.com/volodimier/triplet-sombor-turan/tree/4e2a401f8184e5b5beb3772da118f5c361df3f7b), [Palomar 000225 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000225&version=1), gives the maximum, uniqueness and a positive lower bound on the gap. For a graph of another shape the present estimate multiplies that guarantee by $4t$, where $t$ is its edge deficit. [StatementCheck.lean](StatementCheck.lean) checks the specialization and coefficient. |
| $k=n$ | For connected graphs the score squared is the sum of squared degrees. See the explicit $p=2$ computation in [Caro and Yuster, p. 4](https://doi.org/10.37236/1525). [Bollobás and Nikiforov](https://doi.org/10.37236/1795) discuss the range of validity of degree-power results. A disconnected graph has score zero at $k=n$. |

## Which stability question?

[Erdős](https://www.renyi.hu/~p_erdos/1971-27.pdf) gives a complete multipartite graph dominating the degrees. [Füredi, Theorem 2 and Corollary 3](https://doi.org/10.1016/j.jctb.2015.05.001) (Theorem 1 and Corollary 2 in the [preprint](https://arxiv.org/abs/1501.03129)) bounds deletions to an $r$-partite subgraph and edits to a complete $r$-partite graph. [Juan Pablo Traverso Gianini](https://github.com/jtraverso/turan-stability) independently formalized these classical estimates in Lean. This repository implements the deletion argument directly.

[Korándi, Roberts and Scott](https://doi.org/10.19086/aic.31079) study exact deletion stability close to the extremal edge count. A graph may already be bipartite, so that its deletion cost is zero, yet need many edits to make the two classes balanced and all cross edges present.

**The closest comparison for a balanced target** is Alexander Roberts and Alex Scott, [*Stability results for graphs with a critical edge*](https://doi.org/10.1016/j.ejc.2018.07.004), *European Journal of Combinatorics* 74 (2018), 27–38. [Theorem 1.2 and the following example](https://people.maths.ox.ac.uk/scott/Papers/stability.pdf#page=2) give an $O(n\sqrt{t})$ edit bound to the balanced Turán graph for a fixed forbidden graph with a critical edge and an edge deficit $t=o(n^2)$. This includes the forbidden clique. Shifting vertices between parts realizes that order. Both the square-root dependence and the construction have precedents.

**What is sharp here?** At each fixed relative score tolerance $0\le\varepsilon\le10^{-4}$, take the supremum of $D(G,T_r(n))/n^2$ over all eligible $n,r,k,G$. The [two new Lean statements](Challenge.lean) give the upper bound $R(1-R)$ and rule out every smaller coefficient, with $R=\sqrt{2\varepsilon-\varepsilon^2}/2$. Both the exact function of the tolerance and its uniformity over set sizes and clique limits matter. A bound for fixed $r$ in terms of edge counts alone leaves this question open.

The examples use the classical endpoint $k=n$ and $r=2$. In a triangle-free graph, summing $d(u)+d(v)\le n$ over edges gives $\sum d(v)^2\le ne(G)$. Complete bipartite graphs attain equality. For even $n=2m$, parts $m-j,m+j$ give a score ratio of $\sqrt{1-4(j/n)^2}$ and a minimum of $j(n-j)$ edits. The substantive upper bound shows that other group sizes, odd orders and larger clique limits cannot force a greater normalized distance. This does not determine the sharp function for every fixed $k$ or the largest interval of validity.

## Nearby definitions

- [Basavanagoud and Veerapur, equation (1.7)](https://jims-a.org/index.php/jimsa/article/download/1122/359) sum over paths. A triangle supports three paths of length two and contributes one connected set here. Conversely a four-vertex star is a connected set with no spanning path.
- [Shetty and Bhat](https://doi.org/10.46793/match.91-1.235S) use hyperedges with degrees defined by hypergraph incidence. Turning the connected sets into hyperedges generally changes the degrees used in the weights.

### You and Deng's higher-order Sombor index

Meiling You and Hanyuan Deng, [*On higher-order Sombor index*](https://doi.org/10.22049/cco.2023.28658.1654), *Communications in Combinatorics and Optimization* **9** (3), 579–594 (2024). The [publisher's PDF](https://comb-opt.azaruniv.ac.ir/article_14623_f60f8a2ae984bcb21f7626feb8c776a2.pdf) gives this title on p. 579 and lists 10 September 2023 as the online publication date.

**What is counted.** Equation (4) on [p. 580](https://comb-opt.azaruniv.ac.ir/article_14623_f60f8a2ae984bcb21f7626feb8c776a2.pdf#page=2) sums the Euclidean norm of the full-graph degrees along each path of length $h$. Set $h=k-1$ to compare groups of the same size. A set contributes its weight once for each distinct undirected path spanning it. Our $F_k$ counts the set once whenever it induces a connected graph.

**Pairs and triples.** Both definitions give the ordinary Sombor index on pairs. A connected triple induces either a path or a triangle. The path has one spanning path and the triangle has three. Writing $\mathcal T(G)$ for the unordered triangles and $w_G(S)$ for the weight in our paper gives the exact comparison below.

$$
{}^{2}\!SO(G) = F_3(G) + 2\sum_{S\in\mathcal T(G)} w_G(S).
$$

**Four vertices.** Even on a tree the two counts can differ. The star $K_{1,3}$ has no path of length three. Its order-three path sum is zero, while its four vertices contribute $\sqrt{3^2+1^2+1^2+1^2}=2\sqrt{3}$ to $F_4$.

**Where the results overlap.** The second-order index equals $F_3$ on every triangle-free graph, in particular on trees. Theorem 3 (p. 587) identifies the path and star as the unique minimum and maximum among trees of order $n\ge4$. For $3\le\Delta\le n-3$, Corollary 3 (p. 589) gives the same fixed-maximum-degree tree minimum and equality case as [the earlier Lean theorem on Conjecture 3](https://github.com/volodimier/triplet-sombor-proof/blob/120c26b85d657e50123076fcd0fa8c35c1b672f6/Challenge.lean#L128-L133). The minimizing tree has $\Delta-1$ arms of length one and one arm of length $n-\Delta$.

The paper also studies how the sequence of path indices determines starlike trees of given maximum degree (Corollary 2, p. 583) and tests the second-order index on octane isomers (Section 4). Its tree results provide prior work on the cases above. The paper does not state the all-$k$ clique-free maximum for connected sets, the sharp uniform loss coefficient or the score-to-edit bounds proved here. This comparison settles the scope of this particular citation. It does not establish priority.

## Search coverage

The search covered public web results, arXiv full-text results, accessible journal papers and public Lean projects. Terms included “triplet Sombor”, “connected Sombor”, “connected k-sets”, “higher-order Sombor”, “k-tuple Sombor”, “Sombor index of hypergraphs”, “degree powers”, “clique number”, “forbidden subgraph”, “Turán” and “edit stability”. For the sharp estimate we also examined results on exact Turán stability, balanced edit distance, degree-square sums, critical edges, unbalanced multipartite graphs and the distinction between an edge deficit and a score deficit. The search compared the low-order cases and the whole-graph endpoint. Indexing gaps, other terminology and inaccessible or unpublished work limit what this search can establish.
