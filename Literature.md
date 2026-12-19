# Related results and scope of the search

**19 December 2026.** The search identified no earlier statement combining the same connected induced set score, every admissible set size and clique limit, the sharp uniform coefficient and the explicit edit bound. This is a limited search result. It establishes no priority for either the definition or the theorem.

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

[Erdős](https://www.renyi.hu/~p_erdos/1971-27.pdf) gives a complete multipartite graph dominating the degrees. [Füredi, Theorem 1 and Corollary 2](https://arxiv.org/abs/1501.03129) bounds deletions to an $r$-partite subgraph and edits to a complete $r$-partite graph. [Juan Pablo Traverso Gianini](https://github.com/jtraverso/turan-stability) independently formalized these classical estimates in Lean. This repository implements the deletion argument directly.

[Korándi, Roberts and Scott](https://doi.org/10.19086/aic.31079) study exact deletion stability close to the extremal edge count. They also explain why moving a vertex between parts may have a much greater effect on distance to a balanced copy than on the number of edges. Here the starting quantity is the **connected-set score**. The gap transfers a score guarantee to an edge deficit, and an integer balancing argument gives the distance to a balanced copy. The example in the paper establishes sharpness of the exponent in the score tolerance. We do not claim a best edit prefactor.

## Nearby definitions and a remaining uncertainty

- [Basavanagoud and Veerapur, equation (1.7)](https://jims-a.org/index.php/jimsa/article/download/1122/359) sum over paths. A triangle supports three paths of length two and contributes one connected set here. Conversely a four-vertex star is a connected set with no spanning path.
- [Shetty and Bhat](https://doi.org/10.46793/match.91-1.235S) use hyperedges with degrees defined by hypergraph incidence. Turning the connected sets into hyperedges generally changes the degrees used in the weights.
- The bibliographic record for [Meiling You and Hanyuan Deng, *On higher-order Sombor index*](https://doi.org/10.22049/cco.2023.28658.1654), *Communications in Combinatorics and Optimization* 9 (2024), was located. The full text could not be checked. The extent of any overlap remains unresolved.

## Search coverage

The search covered public web results, arXiv full-text results, accessible journal papers and public Lean projects. Terms included “triplet Sombor”, “connected Sombor”, “connected k-sets”, “higher-order Sombor”, “k-tuple Sombor”, “Sombor index of hypergraphs”, “degree powers”, “clique number”, “forbidden subgraph”, “Turán” and “edit stability”. The search also compared the low-order cases and the whole-graph endpoint. Indexing gaps, other terminology and inaccessible or unpublished work limit what this search can establish.
