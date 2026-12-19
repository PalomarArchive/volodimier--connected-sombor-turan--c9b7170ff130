module

public import Connected.Clone
public import Connected.PartMoment
public import Connected.Nonneg
public import Connected.Correction
public import Connected.Edge
public import Connected.Uniqueness

@[expose] public section

/-!
The degree comparison and the cloning argument serve different purposes.
Degree domination bounds the disconnected-set correction. Cloning controls
the second moment with an edge penalty. Their auxiliary partitions need
not agree.
-/
noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem Z_gap (hr : 0 < r) (hG : G.CliqueFree (r+1)) (C : ℝ)
    (hc : C ≤ n ∨ 0 ≤ Z (turanGraph n r) - C * edges (turanGraph n r)) :
    C * (edges (turanGraph n r) - edges G) ≤ Z (turanGraph n r) - Z G := by
  obtain ⟨c,hc'⟩ := clone_bound G hr hG C
  linarith only [hc'.trans (multi_Z_bound c hr C hc)]

private lemma choose_mul (hn : 3 ≤ n) (hk : 3 ≤ k) :
    N (n-1) (k-1) * (n:ℝ) = (k:ℝ) * N n k := by
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  rw [mul_comm, mul_comm (k:ℝ)]
  unfold N
  exact_mod_cast h

private theorem phi_gap (hr : 0 < r) (hk : 3 ≤ k) (hG : G.CliqueFree (r+1))
    (L : ℝ) (hL : (n:ℝ)^2/4 ≤ L) :
    N (n-1) (k-1) * (Z (turanGraph n r) - Z G) ≤
      Q (turanGraph n r) k + (k:ℝ)*L*m (turanGraph n r) k - (Q G k + (k:ℝ)*L*m G k) := by
  obtain ⟨c,hc⟩ := dominate G hr hG
  have hl : 0 ≤ L := le_trans (by positivity) hL
  have hkg : 2 ≤ k := by omega
  have h₁ := cap_le G hkg hl
  have h₂ := cap_multi_eq (colors n r hr) hkg hl
  have h₃ := correction G hk L (by simpa only [Fintype.card_fin] using hL)
    c hc _ (colors_balanced n r hr)
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  simp only [← turan_colors n r hr]
  linarith only [h₁,h₂,h₃]

private theorem recover (hn : 3 ≤ n) (hk : 3 ≤ k)
    (z : ℝ) (hz : 1/2 ≤ z)
    (hd : ∀ v, z - 1/2 ≤ ((turanGraph n r).degree v:ℝ) ∧
      ((turanGraph n r).degree v:ℝ) ≤ z + 1/2)
    (hphi : (k:ℝ) * N n k * (z / (n-1:ℝ) * (edges (turanGraph n r) - edges G) + 1/4) ≤
      Q (turanGraph n r) k + (k:ℝ)*z^2*m (turanGraph n r) k - (Q G k + (k:ℝ)*z^2*m G k)) :
    Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) * (edges (turanGraph n r) - edges G) ≤
      score (turanGraph n r) k - score G k := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hm := m_le (turanGraph n r) k
  rw [Fintype.card_fin] at hm
  have hpos : 0 < z := by linarith
  have h₀ := centred_le G _ k z hz hd
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (Real.sqrt k * z) by positivity)
  have he : 2 * (Real.sqrt k * z) * (Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) *
        (edges (turanGraph n r) - edges G)) =
      (k:ℝ) * N n k * (z / (n-1:ℝ) * (edges (turanGraph n r) - edges G)) := by
    have := sub_pos.mpr hn'
    field_simp
    rw [Real.sq_sqrt hk'.le]
    ring
  rw [he]
  linarith only [hphi, h₀, mul_le_mul_of_nonneg_left hm hk'.le]

theorem gap_large (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 3 ≤ k)
    (hG : G.CliqueFree (r+1)) (ht : 1 ≤ edges (turanGraph n r) - edges G) :
    Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) * (edges (turanGraph n r) - edges G) ≤
      score (turanGraph n r) k - score G k := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have hr0 : 0 < r := by omega
  have hA : 0 ≤ N (n-1) (k-1) := by unfold N; positivity
  have hKN : 0 ≤ (k:ℝ) * N n k := by unfold N; positivity
  rcases hr.eq_or_lt with h | h
  · subst r
    have hZ := Z_gap G hr0 hG (n:ℝ) (.inl le_rfl)
    have hφ := phi_gap G hr0 hk hG (((n:ℝ)/2)^2) (by linarith)
    refine recover G hn hk ((n:ℝ)/2) (by linarith) edge_z_two ?_
    apply le_trans _ ((mul_le_mul_of_nonneg_left hZ hA).trans hφ)
    rw [← mul_assoc, choose_mul hn hk]
    apply mul_le_mul_of_nonneg_left _ hKN
    have he : (n:ℝ)/2 / (n-1:ℝ) ≤ 3/4 := (div_le_iff₀ hn1).mpr (by linarith)
    linarith only [ht, mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ edges (turanGraph n 2) - edges G)]
  · have hr3 : 3 ≤ r := h
    obtain ⟨z,hlo,hhi,hd⟩ := edge_z_bounded hn hr3
    have hz : (n:ℝ)/2 ≤ z := by linarith
    have hZ := Z_gap G hr0 hG (5*(n:ℝ)/4) (.inr (turan_nonneg hn hr3 hrn))
    have hφ := phi_gap G hr0 hk hG (z^2) (by
      nlinarith only [sq_le_sq' (show -z ≤ (n:ℝ)/2 by linarith) hz])
    refine recover G hn hk z (by linarith) hd ?_
    apply le_trans _ ((mul_le_mul_of_nonneg_left hZ hA).trans hφ)
    have he : z / ((n:ℝ)-1) ≤ 1 := (div_le_iff₀ hn1).mpr (by linarith)
    calc
      _ ≤ (k:ℝ)*N n k * (5/4*(edges (turanGraph n r) - edges G)) := by
        apply mul_le_mul_of_nonneg_left _ hKN
        linarith only [ht, mul_le_mul_of_nonneg_right he
          (by linarith : 0 ≤ edges (turanGraph n r) - edges G)]
      _ = _ := by rw [← choose_mul hn hk]; ring

/-- The gap bound, including the zero-deficit case, on labelled graphs. -/
theorem labelled_gap (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k) :
    FinLower n r k (Real.sqrt k * N n k / (2 * ((n:ℝ)-1))) := by
  intro X _ hX
  by_cases hi : Nonempty (X ≃g turanGraph n r)
  · rw [edges_iso hi.some, score_iso hi.some k, sub_self, sub_self, mul_zero]
  have ht : 1 ≤ edges (turanGraph n r) - edges X := by
    have ht' : 0 < edges (turanGraph n r) - edges X := by
      have hh := edge_deficit_pos X (by omega : 0 < r) hX
      rw [Fintype.card_fin] at hh
      exact hh hi
    rw [sub_pos, edges, edges, Nat.cast_lt] at ht'
    rw [le_sub_iff_add_le, add_comm, edges, edges]
    exact_mod_cast Nat.succ_le_of_lt ht'
  rcases hk.eq_or_lt with h | h
  · subst k
    exact gap_two X hn hr hrn hX ht
  · exact gap_large X hn hr hrn h hX ht

end CS
