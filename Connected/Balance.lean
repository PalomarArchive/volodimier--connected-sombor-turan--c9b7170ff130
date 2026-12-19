module

public import Connected.Model

@[expose] public section
noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r : ℕ}

/-- On two consecutive integers, any function agrees with an affine one. -/
lemma two_sum (a : Fin r → ℕ) (k : ℕ) (ha : ∑ i, a i = n)
    (hk : ∀ i, k ≤ a i ∧ a i ≤ k + 1) (φ : ℕ → ℝ) :
    ∑ i, φ (a i) =
      (r : ℝ) * φ k + ((n : ℝ) - (r : ℝ) * (k : ℝ)) * (φ (k + 1) - φ k) := by
  calc
    _ = ∑ i, (φ k + ((a i : ℝ) - k) * (φ (k + 1) - φ k)) := by
      refine sum_congr rfl fun i _ => ?_
      have hl := hk i
      have h : a i = k ∨ a i = k + 1 := by omega
      rcases h with h | h <;> rw [h] <;> push_cast <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, ha]
      simp

/-- Balanced part sizes with a common total give the same sum for every summand. -/
theorem balanced_sums (a b : Fin r → ℕ) (ha : ∑ i, a i = n) (hb : ∑ i, b i = n)
    (hba : Balanced a) (hbb : Balanced b) (φ : ℕ → ℝ) :
    ∑ i, φ (a i) = ∑ i, φ (b i) := by
  by_cases hu : (univ : Finset (Fin r)).Nonempty
  · obtain ⟨j, _, hj⟩ := exists_min_image _ a hu
    have hl (i : Fin r) : a j ≤ a i := hj i (mem_univ i)
    have ha' (i : Fin r) : a j ≤ a i ∧ a i ≤ a j + 1 := ⟨hl i, hba i j⟩
    have hb' (i : Fin r) : a j ≤ b i ∧ b i ≤ a j + 1 := by
      constructor
      · by_contra hf
        have h : ∑ l, b l < ∑ l, a l := by
          refine sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ i, ?_⟩
          · have := hbb l i
            have := hl l
            omega
          · have := hl i
            omega
        omega
      · by_contra hf
        have h : ∑ l, a l < ∑ l, b l := by
          refine sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ i, ?_⟩
          · have := hbb i l
            have := hba l j
            omega
          · have := hba i j
            omega
        omega
    rw [two_sum a _ ha ha' φ, two_sum b _ hb hb' φ]
  · rw [not_nonempty_iff_eq_empty.mp hu]
    simp

def moved (a : Fin r → ℕ) (i j k : Fin r) : ℕ :=
  if k = i then a i - 1 else if k = j then a j + 1 else a k

lemma split_sum {R : Type} [AddCommMonoid R] (a : Fin r → ℕ)
    {i j : Fin r} (h : i ≠ j) (φ : ℕ → R) :
    ∑ k, φ (a k) = φ (a i) + φ (a j) +
      ∑ k ∈ (univ.erase i).erase j, φ (a k) := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _
    (mem_erase.mpr ⟨h.symm, mem_univ j⟩), add_assoc]

lemma moved_sum {R : Type} [AddCommMonoid R] (a : Fin r → ℕ)
    {i j : Fin r} (h : i ≠ j) (φ : ℕ → R) :
    ∑ k, φ (moved a i j k) = φ (a i - 1) + φ (a j + 1) +
      ∑ k ∈ (univ.erase i).erase j, φ (a k) := by
  rw [split_sum _ h φ]
  congr 1
  · simp [moved, h.symm]
  · apply sum_congr rfl
    intro k hk
    simp [moved, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1]

lemma pair_drop {x y : ℕ} (h : y + 2 ≤ x) :
    (x - 1)^2 + (y + 1)^2 < x^2 + y^2 := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show y + 2 + z - 1 = y + 1 + z by omega]
  nlinarith

theorem balance_sum {n r : ℕ} (a b : Fin r → ℕ) (ha : ∑ i, a i = n) (hb : ∑ i, b i = n)
    (hb' : Balanced b) (φ : ℕ → ℝ)
    (step : ∀ x y : ℕ, y+2 ≤ x → x+y ≤ n → φ x + φ y ≤ φ (x-1) + φ (y+1)) :
    ∑ i, φ (a i) ≤ ∑ i, φ (b i) := by
  suffices ∀ t : ℕ, (∑ i, (a i)^2) < t → ∑ i, φ (a i) ≤ ∑ i, φ (b i) from
    this _ (Nat.lt_succ_self _)
  intro t
  induction t generalizing a with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht
    by_cases hba : Balanced a
    · exact (balanced_sums a b ha hb hba hb' _).le
    obtain ⟨i, hi⟩ := not_forall.mp hba
    obtain ⟨j, hj⟩ := not_forall.mp hi
    have hij : i ≠ j := by intro h; rw [h] at hj; omega
    have hxy : a j + 2 ≤ a i := by omega
    have hsum : a i + a j ≤ n := by
      rw [← ha]
      calc
        _ = ∑ k ∈ {i,j}, a k := (sum_pair hij).symm
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have htotal : ∑ k, moved a i j k = n := by
      rw [moved_sum a hij (fun k => k), ← ha, split_sum a hij (fun k => k)]
      omega
    have hdrop : ∑ k, (moved a i j k)^2 < t := by
      refine lt_of_lt_of_le ?_ (Nat.lt_succ_iff.mp ht)
      rw [moved_sum a hij (fun k => k^2), split_sum a hij (fun k => k^2)]
      exact add_lt_add_left (pair_drop hxy) _
    apply le_trans _ (ih _ htotal hdrop)
    rw [moved_sum a hij φ, split_sum a hij φ]
    exact add_le_add_left (step _ _ hxy hsum) _
end CS
