module

public import Connected

/-!
# Connected sets of arbitrary size in clique-free graphs

All main assertions are independent of any repository for the triplet problem.
The stability conclusions use labelled vertices so the number of differing
pairs is measured directly against a copy on the very same vertex set.
-/

@[expose] public section
noncomputable section
namespace CS
open Finset SimpleGraph

/-- The canonical maximizer is connected as soon as two colors occur. -/
theorem admissible (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    (turanGraph n r).Connected ∧ (turanGraph n r).CliqueFree (r+1) := by
  have hr0 : 0 < r := by omega
  refine ⟨?_, turanGraph_cliqueFree hr0⟩
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  rw [← turan_colors n r hr0]
  refine Connected.mk ?_
  intro u v
  let c := colors n r hr0
  by_cases h : c u = c v
  · -- Two vertices of the same color have a common neighbor of any other color.
    obtain ⟨i, hi⟩ := exists_ne (c u)
    let w := Fin.castLE hrn i
    have hw : c w = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have huw : (multi c).Adj u w := show c u ≠ c w by rw [hw]; exact hi.symm
    have hwv : (multi c).Adj w v := show c w ≠ c v by rw [hw, ← h]; exact hi
    exact huw.reachable.trans hwv.reachable
  · exact Adj.reachable (G := multi c) h

/-- For every finite graph the guaranteed loss scales with the edge deficit. -/
theorem gap_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r k : ℕ) (hn : 3 ≤ Fintype.card V)
    (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V) (hk : 2 ≤ k) (_hkn : k ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) :
    let n := Fintype.card V
    Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) * (edges (turanGraph n r) - edges G) ≤
      score (turanGraph n r) k - score G k := by
  exact lower_transfer G hf (labelled_gap hn hr hrn hk)

/-- All maximizers are precisely relabellings of the balanced complete r-partite graph. -/
theorem maximum {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r k : ℕ) (hn : 3 ≤ Fintype.card V)
    (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V) (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) :
    let n := Fintype.card V
    score G k ≤ score (turanGraph n r) k ∧
    (score G k = score (turanGraph n r) k ↔ Nonempty (G ≃g turanGraph n r)) :=
  unique_of_lower G (by omega : 0 < r) hf (gap_constant_pos _ _ hn hk hkn)
    (labelled_gap hn hr hrn hk)

/-- Every larger coefficient fails, already on pairs in triangle-free graphs. -/
theorem optimal_constant (C : ℝ) (hC : 1/2 < C) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      3 ≤ n ∧ G.CliqueFree 3 ∧ edges (turanGraph n 2) - edges G = 1 ∧
      score (turanGraph n 2) 2 - score G 2 <
        C * Real.sqrt 2 * N n 2 / ((n:ℝ)-1) * (edges (turanGraph n 2) - edges G) :=
  sharpness C hC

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
      editDist G T ≤ (6*ε + 2*Real.sqrt (ε/r)) * (n:ℝ)^2) :=
  stability_of_gap G hn hr hrn hk hkn hG hε hnear (labelled_gap hn hr hrn hk G hG)

/-- At arbitrarily small positive tolerances, a square-root number of edits
as a fraction of n squared is sometimes necessary. -/
theorem optimal_stability_order (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (ε : ℝ),
      3 ≤ n ∧ G.CliqueFree 3 ∧ 0 < ε ∧ ε < δ ∧
      (1-ε) * score (turanGraph n 2) 2 ≤ score G 2 ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        Nonempty (H ≃g turanGraph n 2) → Real.sqrt ε * (n:ℝ)^2 / 4 ≤ editDist G H :=
  sharp_stability δ hδ

/-- With relative score loss at most ε ≤ 1/10000, a balanced copy differs
on at most R(1−R)n² pairs, where R = √(2ε−ε²)/2. -/
theorem exact_stability {n r k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hf : G.CliqueFree (r+1)) (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hnear : (1-ε)*score (turanGraph n r) k ≤ score G k) :
    let R := Real.sqrt (2*ε-ε^2)/2
    ∃ T : SimpleGraph (Fin n), ∃ _ : DecidableRel T.Adj,
      Nonempty (T ≃g turanGraph n r) ∧ editDist G T ≤ R*(1-R)*(n:ℝ)^2 :=
  profile_upper G hn hr hrn hk hkn hf he hes hnear

/-- At each fixed tolerance, every smaller normalized bound fails at
arbitrarily large orders, already with two parts and with k = n. -/
theorem exact_stability_sharp (ε C : ℝ) (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hC : C < (Real.sqrt (2*ε-ε^2)/2)*(1-Real.sqrt (2*ε-ε^2)/2)) (M : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), M ≤ n ∧ 3 ≤ n ∧
      G.CliqueFree 3 ∧ (1-ε)*score (turanGraph n 2) n ≤ score G n ∧
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        Nonempty (T ≃g turanGraph n 2) → C*(n:ℝ)^2 < editDist G T :=
  optimal_profile ε C he hes hC M

end CS
