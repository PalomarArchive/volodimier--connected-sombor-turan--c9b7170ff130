# A sharp Turán bound for connected Sombor sums

**Volodymyr Osmuk** (Project lead) · [@volodimier](https://github.com/volodimier) · [ORCID 0009-0000-4026-2249](https://orcid.org/0009-0000-4026-2249) · [Citation](CITATION.cff)

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Proof guide](Proof.md) · [Verification](Verification.md)

Suppose no $r+1$ dots may all be connected to one another. Score every connected group of $k$ dots by the Euclidean length of its list of degrees. Each degree counts neighbours anywhere in the drawing.

**The same drawing wins for every group size.** Divide the $n$ dots as evenly as possible among $r$ groups. Join every two dots from different groups and leave pairs within each group unjoined. This is the Turán graph $B=T_r(n)$. Every maximizer is a relabelling of $B$.

For example, forbid four mutually adjacent vertices on six dots. The winning graph has three groups of two and twelve edges. All twenty triples are connected. They score $80\sqrt{3}$ in total. The same graph wins for pairs, four-element sets and every other admissible set size.

**How far can a nearly winning drawing be from the winner?** On 200 dots, split them into groups of 99 and 101 and draw every edge between groups. This drawing has just one edge fewer than the winner. Even after relabelling, it takes exactly 199 edge changes to reach two groups of 100. The [sharp stability theorem](#the-best-uniform-bound-for-small-losses) explains this difference.

## What Lean proves

Let $n\ge3$, $2\le r\le n$, $2\le k\le n$, and let $G$ be any simple undirected $K_{r+1}$-free graph on $n$ vertices. Disconnected graphs are included. Define

$$
F_k(G)=\sum_{\substack{S\subseteq V(G),\ |S|=k \\ G[S]\ \mathrm{connected}}}
\sqrt{\sum_{v\in S}d_G(v)^2}.
$$

Each subset contributes once. Write $t=e(B)-e(G)$ for the difference in edge counts. Let $D(G,B)$ be the minimum number of unordered pairs whose adjacency must change to reach some copy of $B$.

| Result | Declaration in the CS namespace |
|---|---|
| The winner is connected and satisfies the clique restriction. | admissible |
| The score drops by at least the bound below. | gap_bound |
| Equality of scores holds exactly up to isomorphism. | maximum |
| Every constant strictly larger than $1/2$ fails on some $k=r=2$ example with $t=1$. | optimal_constant |
| A nearly optimal graph has a small edge deficit and admits the structural certificates below. | stability |
| Arbitrarily small positive tolerances can require at least $\sqrt{\varepsilon}\,n^2/4$ edits, even for $k=r=2$. | optimal_stability_order |
| For every score loss tolerance up to 0.01%, some balanced copy is within the sharper edit bound below. | exact_stability |
| At each such tolerance, every smaller uniform bound fails at arbitrarily large orders. | exact_stability_sharp |

### Loss and its sharp universal coefficient

$$
F_k(B)-F_k(G)\ \ge\ \frac{\sqrt{k}}{2(n-1)}\binom nk\,t.
$$

Sharpness concerns one coefficient valid for the entire family. The best constants with $k$ fixed at three and the exact second-place score are separate questions.

### Stability

If $F_k(G)\ge(1-\varepsilon)F_k(B)$ with $\varepsilon\ge0$, then

$$
t\le 2\varepsilon(n-1)^2,\qquad
D(G,B)\le 3t+n\sqrt{2t/r}\le (6\varepsilon+2\sqrt{\varepsilon/r})n^2.
$$

Deleting at most $t$ edges also gives an $r$-colourable spanning subgraph. Lean exhibits a subgraph for the deletion claim and a copy of $B$ for both edit bounds. These statements use vertices labelled by the initial segment of the natural numbers. The gap and uniqueness results apply directly to arbitrary finite vertex types.

For example, forbid four mutually adjacent dots on 100 vertices. Any score of at least 99.99% of the maximum forces at least 3,332 edges. Deleting at most one edge makes the graph three-colourable. [StatementCheck.lean](StatementCheck.lean) verifies this example with exact arithmetic.

### The best uniform bound for small losses

Suppose $0\le\varepsilon\le 1/10000$ and $F_k(G)\ge (1-\varepsilon)F_k(B)$. Write

$$
R=\frac{\sqrt{2\varepsilon-\varepsilon^2}}{2}.
\qquad\text{Then}\qquad
D(G,B)\le R(1-R)n^2.
$$

At **each fixed tolerance** in this interval, $R(1-R)$ is the supremum of $D(G,B)/n^2$ over all eligible $n,r,k,G$. To see why, set $r=2$, $n=2m$, $k=n$ and $j=\lfloor nR\rfloor$. The complete bipartite graph with parts $m-j$ and $m+j$ meets the score requirement and needs exactly $j(n-j)$ edits. The normalized distances approach the stated bound as $n$ grows. The interval is sufficient for the proof. The best estimates for individual fixed set sizes and the largest possible interval are separate questions.

In the 200-dot example, take $k=200$. The score ratio is $\sqrt{9999/10000}$, about 99.995%. At that exact loss the earlier relative bound permits 412 whole edits. The new bound gives 199. Moving one dot deletes 99 edges and adds 100. [Profile200.lean](tests/Profile200.lean) checks both estimates and proves that every relabelling requires at least 199 edits. See [pages 6–9 of the paper](paper/main.pdf#page=6) for the general proof.

## Connection to the earlier projects

For $k=2$ we recover the ordinary Sombor index. For $k=3$ we recover the [registered triplet definition](https://github.com/volodimier/triplet-sombor-turan/blob/4e2a401f8184e5b5beb3772da118f5c361df3f7b/Challenge.lean). The earlier [Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000225&version=1) covers triples. It guarantees a loss of $\sqrt3\,n(n-2)/48$ for a different shape. The guarantee here for triples is $4t$ times that bound. The supplementary Lean checks compare the definitions and prove the factor.

The [literature notes](Literature.md) compare earlier results and explain the limits of the priority search. The ordinary maximum for connected graphs of given clique number is discussed by [Wali and Guji, Theorem 3](https://doi.org/10.3390/axioms13010066). The triple problem is related to [Ding, Zuo and Jahanbani, Conjecture 2](https://doi.org/10.46793/match.98-1.46726). The deletion argument follows [Füredi, Theorem 2](https://doi.org/10.1016/j.jctb.2015.05.001). [Roberts and Scott, Theorem 1.2](https://doi.org/10.1016/j.ejc.2018.07.004) obtain the square-root order for edits to a balanced graph starting from an edge deficit.

## Palomar submission

This repository contains the full Lean development. The [paper](paper/README.md), proofs and [formalization metadata](formalization.yaml) belong to the same snapshot. If this all-size result already has a Palomar ID, use that ID for a new version. Otherwise submit a new result. The earlier registration 000225 concerns triples alone.

| Field | Value |
|---|---|
| Repository | volodimier/connected-sombor-turan |
| Commit | Full 40-character SHA of the chosen public commit |
| Project path | Leave blank for the repository root |
| Comparator configuration | [comparator.json](comparator.json) |
| Formalization metadata | [formalization.yaml](formalization.yaml) |

[Palomar submission instructions](https://palomar-registry.org/how-to-submit) · [Submission form](https://submit.palomar-registry.org/)

## Reproduce the checks

Install Lean through elan, Python 3, GCC with C++17 and, for the supplementary algebra test, SymPy. Lean and Mathlib are pinned to 4.37.0. On a fresh checkout the following commands fetch the required Mathlib cache and run the local checks.

~~~sh
lake exe cache get $(sed -n 's/^public import //p' Connected/Basic.lean)
python3 verify.py --algebra
~~~

For the Lean proof alone, run **lake build**. The default targets contain no placeholders. The eight intentional placeholders in Challenge.lean belong to the separate specification. Comparator compares those statements to the independently compiled solution.

On Linux with a fully functional bubblewrap sandbox, the additional checks are

~~~sh
lake comparator --config comparator.json --paranoid
lake check --paranoid
~~~

The [verification record](Verification.md) documents the local sandbox configuration. No hosted review is claimed.

## Provenance

Volodymyr Osmuk directed this project. OpenAI ChatGPT and Codex generated the argument, formalization, tests and exposition. The MIT-licensed [triplet Turán project](https://github.com/volodimier/triplet-sombor-turan/tree/4e2a401f8184e5b5beb3772da118f5c361df3f7b) supplied the starting point for the degree comparison, balanced partitions, admissibility and verification tools. A Claude review of the earlier version explored bipartite graphs with a fixed fractional imbalance and prompted the question of sharp stability. No claim of publication priority or human peer review is made.

[MIT license](LICENSE)
