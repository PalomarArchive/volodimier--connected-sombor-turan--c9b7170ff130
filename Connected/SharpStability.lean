module

public import Connected.Sharp
public import Connected.EditsSharp

@[expose] public section

/-!
# Sharpness of the square-root dependence in edit stability

For arbitrarily small positive score tolerances, a complete bipartite graph
with parts differing by two requires order √ε n² edits to reach any copy
of the balanced graph. This rules out a uniform little-o improvement.
-/

noncomputable section
namespace CS
open SimpleGraph

private lemma relative_example (a : ℕ) (ha : 2 ≤ a) :
    ∃ c : Fin (2*a) → Fin 2, (multi c).CliqueFree 3 ∧
      edges (turanGraph (2*a) 2) - edges (multi c) = 1 ∧
      (1 - 1/(a : ℝ)^2) * score (turanGraph (2*a) 2) 2 ≤ score (multi c) 2 := by
  obtain ⟨c, hf, he, fb, fg⟩ := bipartite_witness a ha
  refine ⟨c, hf, he, ?_⟩
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := by linarith
  rw [fb, fg]
  calc
    _ = Real.sqrt 2 * ((a : ℝ)^2-1) * a := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) (by nlinarith))
      exact Real.le_sqrt_of_sq_le (by linarith)

private lemma threshold (a : ℕ) (ha : 2 ≤ a) :
    Real.sqrt (1/(a : ℝ)^2) * ((2*a : ℕ) : ℝ)^2 / 4 ≤ (2:ℝ)*a-1 := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := by linarith
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq (Nat.cast_nonneg a)]
  push_cast
  calc
    _ = (a : ℝ) := by field_simp; ring
    _ ≤ _ := by linarith

/-- At every scale δ, an eligible graph with relative loss at most ε < δ
requires at least √ε n²/4 edge edits to reach any relabelling of the winner. -/
theorem sharp_stability (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (ε : ℝ),
      3 ≤ n ∧ G.CliqueFree 3 ∧ 0 < ε ∧ ε < δ ∧
      (1-ε) * score (turanGraph n 2) 2 ≤ score G 2 ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        Nonempty (H ≃g turanGraph n 2) → Real.sqrt ε * (n:ℝ)^2 / 4 ≤ editDist G H := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max (2 : ℝ) (1/δ))
  have ha' := (max_lt_iff.mp ha).1
  have ha2 : 2 ≤ a := by exact_mod_cast ha'.le
  have hsmall : 1/(a : ℝ)^2 < δ := by
    have hu := (div_lt_iff₀ hδ).mp (max_lt_iff.mp ha).2
    have ha0 : 0 < (a : ℝ) := by linarith
    apply (div_lt_iff₀ (by positivity : 0 < (a : ℝ)^2)).mpr
    exact (by linarith : 1 < δ * a).trans_le (mul_le_mul_of_nonneg_left (by nlinarith) hδ.le)
  obtain ⟨c, hf, he, hs⟩ := relative_example a ha2
  have ha0 : 0 < (a : ℝ) := by linarith
  refine ⟨2*a, multi c, inferInstance, 1/(a : ℝ)^2, by omega, hf, by positivity, hsmall, hs, ?_⟩
  intro H _ hH
  exact (threshold a ha2).trans (edit_lower c he H hH)

end CS
