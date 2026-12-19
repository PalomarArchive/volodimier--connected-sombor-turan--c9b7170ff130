module

public import Connected.EdgeCube

@[expose] public section

/-!
For a complete multipartite graph, the objective Z - C e is additive in
the sizes of the parts. Merging and balancing changes have the same sign
factor, with opposite orientations. This allows a single optimization for
both C = n and C = 5n/4.
-/
noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r : ℕ}

private def term (n : ℕ) (C : ℝ) (x : ℕ) : ℝ :=
  (x:ℝ) * (((n:ℝ)-x)^2 - C/2 * ((n:ℝ)-x))

private theorem total_eq (c : Fin n → Fin r) (C : ℝ) :
    Z (multi c) - C * edges (multi c) = ∑ i, term n C (part c i) := by
  let f : ℕ → ℝ := fun d => (d:ℝ)^2 - C/2*d
  calc
    _ = ∑ v, f ((multi c).degree v) := by
      unfold Z f
      rw [sum_sub_distrib, ← mul_sum, edge_degree_sum]
      ring
    _ = _ := by
      rw [sum_multi, Fintype.card_fin]
      refine sum_congr rfl fun i _ => ?_
      have hl := single_le_sum (f := part c) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [sum_part, Fintype.card_fin] at hl
      unfold f term
      rw [Nat.cast_sub hl]

private theorem merge_term (x y : ℕ) (C : ℝ) :
    term n C (x+y) + term n C 0 - (term n C x + term n C y) =
      (x:ℝ) * y * (C - n - 3*((n:ℝ)-x-y)) := by
  unfold term
  push_cast
  ring

private theorem move_term (x y : ℕ) (C : ℝ) (h : y+2 ≤ x) :
    term n C (x-1) + term n C (y+1) - (term n C x + term n C y) =
      ((x:ℝ)-y-1) * (n + 3*((n:ℝ)-x-y) - C) := by
  unfold term
  rw [Nat.cast_sub (show 1 ≤ x by omega)]
  push_cast
  ring

private def merged (a : Fin r → ℕ) (i j k : Fin r) : ℕ :=
  if k = i then a i + a j else if k = j then 0 else a k

private lemma merged_sum {R : Type} [AddCommMonoid R] (a : Fin r → ℕ)
    {i j : Fin r} (h : i ≠ j) (φ : ℕ → R) :
    ∑ k, φ (merged a i j k) = φ (a i + a j) + φ 0 +
      ∑ k ∈ (univ.erase i).erase j, φ (a k) := by
  rw [split_sum _ h φ]
  congr 1
  · simp [merged, h.symm]
  · apply sum_congr rfl
    intro k hk
    simp [merged, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1]

private theorem max_partition (a : Fin r → ℕ) (ha : ∑ i, a i = n) (φ : ℕ → ℝ) :
    ∃ b : Fin r → ℕ, (∑ i, b i = n) ∧
      (∀ c : Fin r → ℕ, ∑ i, c i = n → ∑ i, φ (c i) ≤ ∑ i, φ (b i)) ∧
      (∀ c : Fin r → ℕ, ∑ i, c i = n → ∑ i, φ (b i) ≤ ∑ i, φ (c i) →
        ∑ i, (b i)^2 ≤ ∑ i, (c i)^2) := by
  classical
  let S := (Fintype.piFinset (fun _ : Fin r => range (n+1))).filter
    (fun c => ∑ i, c i = n)
  have hs (c : Fin r → ℕ) : c ∈ S ↔ ∑ i, c i = n := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le
  let obj := fun c : Fin r → ℕ => ∑ i, φ (c i)
  obtain ⟨d,hd,hmax⟩ := S.exists_max_image obj ⟨a,(hs a).mpr ha⟩
  let S' := S.filter fun c => obj d ≤ obj c
  obtain ⟨b,hb,hmin⟩ := S'.exists_min_image (fun c => ∑ i, (c i)^2)
    ⟨d,mem_filter.mpr ⟨hd,le_rfl⟩⟩
  obtain ⟨hb,hdb⟩ := mem_filter.mp hb
  exact ⟨b, (hs b).mp hb, fun c hc => (hmax c ((hs c).mpr hc)).trans hdb,
    fun c hc hbc => hmin c (mem_filter.mpr ⟨(hs c).mpr hc,hdb.trans hbc⟩)⟩

private theorem parts_bound (a b : Fin r → ℕ) (ha : ∑ i, a i = n) (hb : ∑ i, b i = n)
    (hbal : Balanced b) (C : ℝ) (hc : C ≤ n ∨ 0 ≤ ∑ i, term n C (b i)) :
    ∑ i, term n C (a i) ≤ ∑ i, term n C (b i) := by
  obtain ⟨d,hd,hmax,hmin⟩ := max_partition a ha (term n C)
  apply (hmax a ha).trans
  by_cases h : Balanced d
  · exact (balanced_sums _ _ hd hb h hbal (term n C)).le
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨j,hj⟩ := not_forall.mp hi
  have hij : i ≠ j := by intro hh; subst j; omega
  have hxy : d j + 2 ≤ d i := by omega
  have ht : ∑ k, moved d i j k = n := by
    rw [moved_sum d hij (fun k => k), ← hd, split_sum d hij (fun k => k)]
    omega
  have hstrict : ∑ k, term n C (moved d i j k) < ∑ k, term n C (d k) := by
    by_contra! hle
    have := hmin _ ht hle
    rw [moved_sum d hij (fun k => k^2), split_sum d hij (fun k => k^2)] at this
    exact (not_le_of_gt (add_lt_add_left (pair_drop hxy) _)) this
  rw [moved_sum d hij, split_sum d hij, add_lt_add_iff_right] at hstrict
  have hsign : (n:ℝ) + 3*((n:ℝ)-d i-d j) < C := by
    have hpos : 0 ≤ (d i:ℝ) - d j - 1 := by
      have hh : (d j:ℝ) + 2 ≤ d i := by exact_mod_cast hxy
      linarith
    have hneg := sub_neg.mpr hstrict
    rw [move_term _ _ _ hxy] at hneg
    exact lt_of_not_ge fun hh => (not_le_of_gt hneg) (mul_nonneg hpos (sub_nonneg.mpr hh))
  have pos : 0 < (d i:ℝ) := by exact_mod_cast (show 0 < d i by omega)
  have hm (l : Fin r) (hil : i ≠ l) (hl : 0 < d l) :
      C ≤ (n:ℝ) + 3*((n:ℝ)-d i-d l) := by
    have htotal : ∑ k, merged d i l k = n := by
      rw [merged_sum d hil (fun k => k), ← hd, split_sum d hil (fun k => k), add_zero]
    have hle := hmax _ htotal
    rw [merged_sum d hil, split_sum d hil, add_le_add_iff_right] at hle
    have he := sub_nonpos.mpr hle
    rw [merge_term] at he
    by_contra! hgt
    exact (not_lt_of_ge he) (mul_pos (mul_pos pos (by exact_mod_cast hl)) (by linarith))
  have hj0 : d j = 0 := by
    by_contra! hjne
    exact hsign.not_ge (hm j hij (Nat.pos_of_ne_zero hjne))
  rw [hj0, Nat.cast_zero, sub_zero] at hsign
  have hz (l : Fin r) (hl : l ≠ i) : d l = 0 := by
    by_contra! hl'
    have hle := hm l hl.symm (Nat.pos_of_ne_zero hl')
    linarith [Nat.cast_nonneg (α := ℝ) (d l)]
  have he : d i = n := by
    rw [← hd, sum_eq_single_of_mem i (mem_univ _) (fun l _ hl => hz l hl)]
  rw [he] at hsign
  rcases hc with hle | hnon
  · linarith
  · apply le_trans _ hnon
    exact sum_nonpos fun l _ => by
      by_cases hl : l = i
      · simp [term, hl, he]
      · simp [term, hz l hl]

theorem multi_Z_bound (c : Fin n → Fin r) (hr : 0 < r) (C : ℝ)
    (hc : C ≤ n ∨ 0 ≤ Z (turanGraph n r) - C * edges (turanGraph n r)) :
    Z (multi c) - C * edges (multi c) ≤ Z (turanGraph n r) - C * edges (turanGraph n r) := by
  simp only [← turan_colors n r hr] at hc ⊢
  rw [total_eq] at hc
  rw [total_eq, total_eq]
  exact parts_bound _ _ (by rw [sum_part, Fintype.card_fin]) (by rw [sum_part, Fintype.card_fin])
    (colors_balanced n r hr) C hc

end CS
