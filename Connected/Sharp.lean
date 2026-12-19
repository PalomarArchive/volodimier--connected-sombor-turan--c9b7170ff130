module

public import Connected.SharpPairs

@[expose] public section

/-!
# Sharpness of the uniform coefficient

With two parts and connected pairs, the balanced graph has equally sized
parts. Moving one vertex costs exactly one edge. An elementary estimate
on the difference of the two scores suffices for every larger coefficient.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

private lemma parts_balanced_even (a : ℕ) :
    part (colors (2*a) 2 (by decide)) 0 = a ∧
    part (colors (2*a) 2 (by decide)) 1 = a := by
  let c := colors (2*a) 2 (by decide)
  have ht := parts_two c
  rw [Fintype.card_fin] at ht
  have hb : Balanced (part c) := colors_balanced _ _ _
  have := hb 0 1
  have := hb 1 0
  change part c 0 = a ∧ part c 1 = a
  omega

private lemma uneven_parts (a : ℕ) (ha : 2 ≤ a) :
    ∃ c : Fin (2*a) → Fin 2, part c 0 = a-1 ∧ part c 1 = a+1 := by
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
    (show a-1 ≤ #(univ : Finset (Fin (2*a))) by simp; omega)
  let c : Fin (2*a) → Fin 2 := fun v => if v ∈ t then 0 else 1
  have hc : part c 0 = a-1 := by
    have hh : univ.filter (fun v => c v = 0) = t := by
      ext v
      by_cases h : v ∈ t <;> simp [h, c]
    rw [part, hh, ht]
  have hs := parts_two c
  rw [Fintype.card_fin, hc] at hs
  exact ⟨c, hc, by omega⟩

private lemma bipartite_values {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [inst : DecidableRel G.Adj] (c : V → Fin 2) (he : G = multi c) :
    edges G = (part c 0 : ℝ) * (part c 1 : ℝ) ∧
    score G 2 = Real.sqrt ((part c 0 : ℝ)^2 + (part c 1 : ℝ)^2) * edges G := by
  subst G
  rw [show inst = instDecidableRelAdjMulti c from Subsingleton.elim _ _]
  exact ⟨edges_multi_two c, score_multi_two c⟩

/-- Rationalizing the radical yields a bound within one unit of half the part size. -/
private lemma sharp_bound (x : ℝ) (hx : 2 ≤ x) :
    x^3 - (x^2-1) * Real.sqrt (x^2+1) < x/2 + 1 := by
  let y := Real.sqrt (x^2+1)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2 = x^2+1 := Real.sq_sqrt (by positivity)
  have hxy : x * (y-x) ≤ 1 := by nlinarith [sq_nonneg (y-x)]
  have hid : (x^3 - (x^2-1) * y) * (y+x) = x*y+1 := by
    linear_combination -(x^2-1)*hy2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ y+x by linarith)
  change (x^3 - (x^2-1) * y) * (y+x) < (x/2 + 1) * (y+x)
  rw [hid]
  nlinarith

private lemma pair_normalization (a : ℕ) (ha : 2 ≤ a) (C : ℝ) :
    C * Real.sqrt 2 * N (2*a) 2 / (((2*a : ℕ) : ℝ)-1) = Real.sqrt 2 * (C * a) := by
  have h2 : (2 : ℝ) * N (2*a) 2 = ((2*a : ℕ) : ℝ) * (((2*a : ℕ) : ℝ)-1) := by
    have ht : (2 : ℝ) * N (2*a) 2 = ((2*a : ℕ) : ℝ) * ((2*a-1 : ℕ) : ℝ) := by
      unfold N
      exact_mod_cast Nat.two_mul_choose_two (2*a)
    rw [Nat.cast_sub (by omega : 1 ≤ 2*a), Nat.cast_one] at ht
    exact ht
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : ((2*a : ℕ) : ℝ)-1 ≠ 0 := by push_cast; linarith
  apply (div_eq_iff hn).mpr
  push_cast at h2 ⊢
  linear_combination C * Real.sqrt 2 / 2 * h2

/-- The graphs with part sizes (a,a) and (a-1,a+1) supply both sharpness examples. -/
theorem bipartite_witness (a : ℕ) (ha : 2 ≤ a) :
    ∃ c : Fin (2*a) → Fin 2,
      (multi c).CliqueFree 3 ∧ edges (turanGraph (2*a) 2) - edges (multi c) = 1 ∧
      score (turanGraph (2*a) 2) 2 = Real.sqrt 2 * (a : ℝ)^3 ∧
      score (multi c) 2 = Real.sqrt 2 * ((a : ℝ)^2-1) * Real.sqrt ((a : ℝ)^2+1) := by
  obtain ⟨c, h0, h1⟩ := uneven_parts a ha
  have hcol : (multi c).Colorable 2 := ⟨Coloring.mk c (fun h => h)⟩
  obtain ⟨eb, fb⟩ := bipartite_values _ _ (turan_colors (2*a) 2 (by decide)).symm
  obtain ⟨eg, fg⟩ := bipartite_values _ c rfl
  obtain ⟨h0b,h1b⟩ := parts_balanced_even a
  rw [h0b, h1b] at eb fb
  rw [h0, h1, Nat.cast_sub (by omega : 1 ≤ a)] at eg fg
  push_cast at eg fg
  have he : edges (turanGraph (2*a) 2) - edges (multi c) = 1 := by rw [eb, eg]; ring
  refine ⟨c, hcol.cliqueFree (by decide), he, ?_, ?_⟩
  · rw [fb, eb, show (a : ℝ)^2 + (a : ℝ)^2 = 2 * (a : ℝ)^2 by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg a)]
    ring
  · rw [fg, eg, show ((a : ℝ)-1)^2 + ((a : ℝ)+1)^2 = 2 * ((a : ℝ)^2+1) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring

private lemma pair_example (a : ℕ) (ha : 2 ≤ a) (C : ℝ) (hc : (a : ℝ)/2 + 1 < C * a) :
    ∃ (G : SimpleGraph (Fin (2*a))) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ edges (turanGraph (2*a) 2) - edges G = 1 ∧
      score (turanGraph (2*a) 2) 2 - score G 2 <
        C * Real.sqrt 2 * N (2*a) 2 / (((2*a : ℕ) : ℝ)-1) *
          (edges (turanGraph (2*a) 2) - edges G) := by
  obtain ⟨c, hf, he, fb, fg⟩ := bipartite_witness a ha
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨multi c, inferInstance, hf, he, ?_⟩
  rw [he, mul_one, pair_normalization a ha C, fb, fg]
  have hlt := mul_lt_mul_of_pos_left ((sharp_bound a ha').trans hc)
    (show 0 < Real.sqrt 2 by positivity)
  linarith only [hlt]

/-- Every larger coefficient fails for an explicit family of triangle-free graphs
with a single edge of deficit and connected sets of size two. -/
theorem sharpness (C : ℝ) (hC : 1/2 < C) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      3 ≤ n ∧ G.CliqueFree 3 ∧ edges (turanGraph n 2) - edges G = 1 ∧
      score (turanGraph n 2) 2 - score G 2 <
        C * Real.sqrt 2 * N n 2 / ((n : ℝ)-1) * (edges (turanGraph n 2) - edges G) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max (2 : ℝ) (1 / (C - 1/2)))
  have ha2 : 2 ≤ a := by exact_mod_cast (max_lt_iff.mp ha).1.le
  have hc := (div_lt_iff₀ (by linarith : 0 < C - 1/2)).mp (max_lt_iff.mp ha).2
  obtain ⟨G, inst, hg⟩ := pair_example a ha2 C (by linarith)
  exact ⟨2*a, G, inst, by omega, hg⟩

end CS
