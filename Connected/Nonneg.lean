module

public import Connected.EdgeCube

@[expose] public section

/-!
For at least three parts, the Turán graph has average degree at least
five eighths of its order. Summing squares about this value gives the
nonnegative reference objective for the squared-degree comparison.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r : ℕ}

private theorem lower_turanNumber (hn : 3 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n) :
    5 * n^2 ≤ 16 * turanNumber n r := by
  have hm : turanNumber n 3 ≤ turanNumber n r :=
    strictMonoOn_turanNumber.monotoneOn ⟨by decide, hn⟩ ⟨by omega, hrn⟩ hr
  rw [turanNumber_three] at hm
  by_cases h : 6 ≤ n
  · have hs : 36 ≤ n^2 := by nlinarith
    omega
  · interval_cases n <;> norm_num at hm ⊢ <;> omega

theorem turan_nonneg (hn : 3 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n) :
    0 ≤ Z (turanGraph n r) - (5 * (n:ℝ) / 4) * edges (turanGraph n r) := by
  let B := turanGraph n r
  have ht : 5 * (n:ℝ)^2 ≤ 16 * edges B := by
    unfold B edges
    exact_mod_cast lower_turanNumber hn hr hrn
  have h : 0 ≤ ∑ v, ((B.degree v:ℝ)^2 - (5 * (n:ℝ) / 4) * B.degree v +
      (5 * (n:ℝ) / 8)^2) := by
    refine sum_nonneg fun v _ => ?_
    linarith only [sq_nonneg ((B.degree v:ℝ) - 5 * (n:ℝ) / 8)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, edge_degree_sum,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h
  change 0 ≤ Z B - (5 * (n:ℝ) / 4) * edges B
  unfold Z
  linarith only [h, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]

end CS
