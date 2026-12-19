module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# A quantitative Turán theorem for connected sets of any size

Independent specification for Comparator. This file imports only Mathlib.
Its eight placeholders mark the questions. Solution supplies every proof
without importing this file.

Let 3 ≤ n, 2 ≤ r ≤ n and 2 ≤ k ≤ n. A simple graph on n vertices may be
disconnected but may contain no clique on r+1 vertices. Count unordered
k-element subsets once each when the graph they induce is connected.
The summand is the Euclidean norm of the k degrees in the full graph.

The balanced complete r-partite graph uniquely wins up to isomorphism.
Each unit of edge deficit costs at least √k times binomial(n,k) divided by
2(n-1). The constant 1/2 is best uniformly in n,r,k. Arbitrarily small
relative losses can require order √ε times n² individual edge edits.
For each fixed ε in [0,1/10000], the least uniform upper bound for
the fraction of changed pairs, normalized by n², is R(1−R) with
R = √(2ε−ε²)/2. This optimizes over all orders, clique limits and k.
-/

@[expose] public section
noncomputable section
namespace CS
open Finset SimpleGraph

/-- All connected induced subsets, counted once each. -/
def sets {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard k).filter (fun s => (G.induce (s : Set V)).Connected)

/-- The degrees are measured in the full graph. -/
def weight {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : ℝ := Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)

def score {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ∑ s ∈ sets G k, weight G s

def N (n k : ℕ) : ℝ := (n.choose k : ℝ)

def edges {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ := G.edgeFinset.card

/-- Each pair of vertices with different adjacency contributes one edit. -/
def editDist {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : SimpleGraph V) [DecidableRel T.Adj] : ℝ :=
  ((G.edgeFinset \ T.edgeFinset).card : ℝ) + ((T.edgeFinset \ G.edgeFinset).card : ℝ)

/-- The canonical maximizer is connected as soon as two colors occur. -/
theorem admissible (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    (turanGraph n r).Connected ∧ (turanGraph n r).CliqueFree (r+1) := by
  sorry

/-- For every finite graph the guaranteed loss scales with the edge deficit. -/
theorem gap_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r k : ℕ) (hn : 3 ≤ Fintype.card V)
    (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V) (hk : 2 ≤ k) (_hkn : k ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) :
    let n := Fintype.card V
    Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) * (edges (turanGraph n r) - edges G) ≤
      score (turanGraph n r) k - score G k := by
  sorry

/-- All maximizers are precisely relabellings of the balanced complete r-partite graph. -/
theorem maximum {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r k : ℕ) (hn : 3 ≤ Fintype.card V)
    (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V) (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) :
    let n := Fintype.card V
    score G k ≤ score (turanGraph n r) k ∧
    (score G k = score (turanGraph n r) k ↔ Nonempty (G ≃g turanGraph n r)) := by
  sorry

/-- Every larger coefficient fails, already on pairs in triangle-free graphs. -/
theorem optimal_constant (C : ℝ) (hC : 1/2 < C) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      3 ≤ n ∧ G.CliqueFree 3 ∧ edges (turanGraph n 2) - edges G = 1 ∧
      score (turanGraph n 2) 2 - score G 2 <
        C * Real.sqrt 2 * N n 2 / ((n:ℝ)-1) * (edges (turanGraph n 2) - edges G) := by
  sorry

/-- Recover an edge bound, a colourable subgraph and a nearby copy of the winner. -/
theorem stability {n r k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hG : G.CliqueFree (r+1)) (hε : 0 ≤ ε)
    (hnear : (1-ε) * score (turanGraph n r) k ≤ score G k) :
    let t := edges (turanGraph n r) - edges G
    t ≤ 2 * ε * ((n:ℝ)-1)^2 ∧
    (∃ H : SimpleGraph (Fin n), ∃ _inst : DecidableRel H.Adj,
      H ≤ G ∧ H.Colorable r ∧ edges G - edges H ≤ t) ∧
    (∃ T : SimpleGraph (Fin n), ∃ _inst : DecidableRel T.Adj,
      Nonempty (T ≃g turanGraph n r) ∧
      editDist G T ≤ 3*t + (n:ℝ)*Real.sqrt (2*t/r) ∧
      editDist G T ≤ (6*ε + 2*Real.sqrt (ε/r)) * (n:ℝ)^2) := by
  sorry

/-- At arbitrarily small positive tolerances, a square-root number of edits
as a fraction of n squared is sometimes necessary. -/
theorem optimal_stability_order (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (ε : ℝ),
      3 ≤ n ∧ G.CliqueFree 3 ∧ 0 < ε ∧ ε < δ ∧
      (1-ε) * score (turanGraph n 2) 2 ≤ score G 2 ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        Nonempty (H ≃g turanGraph n 2) → Real.sqrt ε * (n:ℝ)^2 / 4 ≤ editDist G H := by
  sorry

/-- With relative score loss at most ε ≤ 1/10000, a balanced copy differs
on at most R(1−R)n² pairs, where R = √(2ε−ε²)/2. -/
theorem exact_stability {n r k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hf : G.CliqueFree (r+1)) (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hnear : (1-ε)*score (turanGraph n r) k ≤ score G k) :
    let R := Real.sqrt (2*ε-ε^2)/2
    ∃ T : SimpleGraph (Fin n), ∃ _ : DecidableRel T.Adj,
      Nonempty (T ≃g turanGraph n r) ∧ editDist G T ≤ R*(1-R)*(n:ℝ)^2 := by
  sorry

/-- At each fixed tolerance, every smaller normalized bound fails at
arbitrarily large orders, already with two parts and with k = n. -/
theorem exact_stability_sharp (ε C : ℝ) (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hC : C < (Real.sqrt (2*ε-ε^2)/2)*(1-Real.sqrt (2*ε-ε^2)/2)) (M : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), M ≤ n ∧ 3 ≤ n ∧
      G.CliqueFree 3 ∧ (1-ε)*score (turanGraph n 2) n ≤ score G n ∧
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        Nonempty (T ≃g turanGraph n 2) → C*(n:ℝ)^2 < editDist G T := by
  sorry

end CS
