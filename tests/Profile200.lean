module

public import Connected.Whole
public import Connected.TwoEdits

/-!
The 200-vertex example uses only bipartite counts and exact real arithmetic.
It evaluates both bounds exactly and proves the minimum distance directly,
without enumerating vertex sets or invoking the general profile theorem.
-/

@[expose] public section
noncomputable section
namespace Profile200
open SimpleGraph CS

def loss : ℝ := 1 - Real.sqrt (9999 / 10000)

/-- The precise tolerance lies in the range of the sharper bound. -/
theorem tolerance : 0 ≤ loss ∧ loss ≤ 1 / 10000 := by
  have h₀ : Real.sqrt (9999 / 10000) ≤ 1 := Real.sqrt_le_iff.mpr (by norm_num)
  have h₁ : 9999 / 10000 ≤ Real.sqrt (9999 / 10000) := Real.le_sqrt_of_sq_le (by norm_num)
  unfold loss
  constructor <;> linarith

/-- At this tolerance the new bound is exactly 199. -/
theorem profile_value :
    (Real.sqrt (2*loss-loss^2)/2) * (1-Real.sqrt (2*loss-loss^2)/2) * 200^2 = 199 := by
  have h : 2*loss-loss^2 = 1/10000 := by
    unfold loss
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9999/10000)]
  have hs : Real.sqrt (1/10000) = 1/100 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [h, hs]
  norm_num

/-- The earlier relative estimate allows 412 whole edits at this tolerance. -/
theorem previous_value :
    let bound := (6*loss + 2*Real.sqrt (loss/2)) * 200^2
    412 ≤ bound ∧ bound < 413 := by
  have h₀ : 1/20000 ≤ loss := by
    have hu : Real.sqrt (9999/10000) ≤ 19999/20000 := Real.sqrt_le_iff.mpr (by norm_num)
    unfold loss
    linarith
  have h₁ : loss ≤ 5001/100000000 := by
    have hl : 99994999/100000000 ≤ Real.sqrt (9999/10000) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    unfold loss
    linarith
  have h₂ : 1/200 ≤ Real.sqrt (loss/2) := Real.le_sqrt_of_sq_le (by linarith)
  have h₃ : Real.sqrt (loss/2) ≤ 5001/1000000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  dsimp only
  constructor <;> linarith

/-- Moving a single vertex realizes the lower bound against all balanced copies. -/
theorem example_200 :
    ∃ c : Fin 200 → Fin 2, part c 0 = 99 ∧ part c 1 = 101 ∧
      (multi c).CliqueFree 3 ∧ edges (turanGraph 200 2) - edges (multi c) = 1 ∧
      (1-loss)*score (turanGraph 200 2) 200 = score (multi c) 200 ∧
      (∀ (T : SimpleGraph (Fin 200)) [DecidableRel T.Adj],
        Nonempty (T ≃g turanGraph 200 2) → 199 ≤ editDist (multi c) T) ∧
      (∃ (T : SimpleGraph (Fin 200)) (_ : DecidableRel T.Adj),
        Nonempty (T ≃g turanGraph 200 2) ∧ editDist (multi c) T = 199) := by
  obtain ⟨c,hf,h0,hg,hb⟩ := whole_example 100 1 (by decide) (by decide)
  have hs := parts_two c
  rw [Fintype.card_fin, h0] at hs
  have h1 : part c 1 = 101 := by omega
  have hed : edges (turanGraph 200 2) - edges (multi c) = 1 := by
    have h : edges (turanGraph 200 2) = 10000 := by
      change (turanNumber 200 2 : ℝ) = 10000
      rw [turanNumber_two]
      norm_num
    rw [h, edges_multi_two, h0, h1]
    norm_num
  have hscore : (1-loss)*score (turanGraph 200 2) 200 = score (multi c) 200 := by
    change (1-loss)*score (turanGraph (2*100) 2) (2*100) = score (multi c) (2*100)
    rw [hb, hg, loss, sub_sub_cancel, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9999/10000)]
    apply congrArg Real.sqrt
    norm_num
  have hlow (T : SimpleGraph (Fin 200)) [DecidableRel T.Adj]
      (hT : Nonempty (T ≃g turanGraph 200 2)) : 199 ≤ editDist (multi c) T := by
    have h := two_lower (a := 100) (j := 1) c (by decide) h0 T hT
    norm_num at h
    exact h
  refine ⟨c, h0, h1, hf, hed, hscore, hlow, ?_⟩
  have hc : internal (multi c) c ≤ edges (multi c) - edges (multi c) := by
    simp [internal]
  obtain ⟨j, T, inst, hi, he, hu⟩ := two_upper (n := 200) (multi c) c hc
  rw [hed] at he
  norm_num at he hu
  have hj : (j:ℝ) = 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨T, inst, hi, le_antisymm ?_ (hlow T hi)⟩
  rw [hj] at hu
  norm_num at hu
  exact hu

end Profile200

#print axioms Profile200.tolerance
#print axioms Profile200.profile_value
#print axioms Profile200.previous_value
#print axioms Profile200.example_200
