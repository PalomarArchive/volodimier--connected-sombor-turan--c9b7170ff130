module

public import Connected.SharpPairs

@[expose] public section

/-!
# Scoring the entire vertex set

For two nonempty parts the complete bipartite graph is connected, so there
is a single set to count at k = n. Its squared weight is n times the product
of the part sizes.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} [Fintype V]

/-- The second degree moment of a complete bipartite graph. -/
theorem whole_moment (c : V → Fin 2) :
    Z (multi c) = (Fintype.card V : ℝ) * ((part c 0 : ℝ) * part c 1) := by
  have he := sum_multi c (fun d => (d : ℝ)^2)
  rw [Z, he, show (univ : Finset (Fin 2)) = {0, 1} by decide,
    sum_pair (by decide), ← parts_two c, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  push_cast
  ring

private theorem whole_sets (c : V → Fin 2) (h0 : 0 < part c 0) (h1 : 0 < part c 1) :
    sets (multi c) (Fintype.card V) = {univ} := by
  obtain ⟨v,hv⟩ := card_pos.mp h0
  obtain ⟨w,hw⟩ := card_pos.mp h1
  have hvw : (multi c).Adj v w := by
    change c v ≠ c w
    rw [(mem_filter.mp hv).2, (mem_filter.mp hw).2]
    decide
  ext s
  rw [mem_sets_iff, mem_singleton]
  constructor
  · intro hs
    exact eq_univ_of_card s hs.1
  · rintro rfl
    refine ⟨card_univ, ?_⟩
    let S : Set V := ↑(univ : Finset V)
    let x : S := ⟨v, mem_univ _⟩
    let y : S := ⟨w, mem_univ _⟩
    change ((multi c).induce S).Connected
    refine (connected_iff_exists_forall_reachable _).mpr ⟨x, fun z => ?_⟩
    by_cases hz : c v = c z
    · have hxy : ((multi c).induce S).Adj x y := hvw
      refine hxy.reachable.trans (Adj.reachable ?_)
      exact fun he => hvw (hz.trans he.symm)
    · exact Adj.reachable hz

/-- At the full order the score is the square root of the second moment. -/
theorem whole_score (G : SimpleGraph V) [inst : DecidableRel G.Adj]
    (c : V → Fin 2) (he : G = multi c) (h0 : 0 < part c 0) (h1 : 0 < part c 1) :
    score G (Fintype.card V) =
      Real.sqrt ((Fintype.card V : ℝ) * ((part c 0 : ℝ) * part c 1)) := by
  subst G
  rw [show inst = instDecidableRelAdjMulti c from Subsingleton.elim _ _,
    score, whole_sets c h0 h1, sum_singleton, ← whole_moment c]
  rfl

/-- For every integral imbalance smaller than a half of the order, compare
the two complete bipartite graphs by scoring their whole vertex sets. -/
theorem whole_example (a j : ℕ) (ha : 2 ≤ a) (hj : j < a) :
    ∃ c : Fin (2*a) → Fin 2, (multi c).CliqueFree 3 ∧ part c 0 = a-j ∧
      score (multi c) (2*a) = Real.sqrt (((2*a:ℕ):ℝ)*((a:ℝ)^2-(j:ℝ)^2)) ∧
      score (turanGraph (2*a) 2) (2*a) = Real.sqrt (((2*a:ℕ):ℝ)*(a:ℝ)^2) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
    (show a-j ≤ #(univ : Finset (Fin (2*a))) by simp; omega)
  let c : Fin (2*a) → Fin 2 := fun v => if v ∈ t then 0 else 1
  have h0 : part c 0 = a-j := by
    have hh : univ.filter (fun v => c v = 0) = t := by
      ext v
      by_cases h : v ∈ t <;> simp [h, c]
    rw [part, hh, ht]
  have hs := parts_two c
  rw [Fintype.card_fin, h0] at hs
  have h1 : part c 1 = a+j := by omega
  have hcol : (multi c).Colorable 2 := ⟨Coloring.mk c (fun h => h)⟩
  refine ⟨c, hcol.cliqueFree (by decide), h0, ?_, ?_⟩
  · have h := whole_score (multi c) c rfl (by omega) (by omega)
    rw [Fintype.card_fin, h0, h1, Nat.cast_sub hj.le, Nat.cast_add] at h
    rw [h, show ((a:ℝ)-j)*(a+j) = (a:ℝ)^2-(j:ℝ)^2 by ring]
  · let d := colors (2*a) 2 (by decide)
    have hsum := parts_two d
    rw [Fintype.card_fin] at hsum
    have hb : Balanced (part d) := colors_balanced _ _ _
    have := hb 0 1
    have := hb 1 0
    have hd0 : part d 0 = a := by omega
    have hd1 : part d 1 = a := by omega
    have h := whole_score (turanGraph (2*a) 2) d (turan_colors _ _ _).symm
      (by omega) (by omega)
    rw [Fintype.card_fin, hd0, hd1, ← sq] at h
    exact h

end CS
