module

public import Connected.Correction
public import Connected.Domination
public import Connected.Counts

@[expose] public section

/-!
# Incidence comparison at a reduced centre

The sharp stability proof scales the centre by one minus the relative
tolerance. The correction stays monotone and convex over this range.
-/

noncomputable section
namespace CS
open SimpleGraph

/-- The incidence comparison still holds with a small decrease in the
squared centre. -/
theorem shifted_phi {n r k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 0 < r) (hk : 3 ≤ k) (hG : G.CliqueFree (r+1))
    (L : ℝ) (hL : (4999/20000:ℝ)*(n:ℝ)^2 ≤ L) :
    N (n-1) (k-1) * (Z (turanGraph n r) - Z G) ≤
      Q (turanGraph n r) k + (k:ℝ)*L*m (turanGraph n r) k - (Q G k + (k:ℝ)*L*m G k) := by
  obtain ⟨c,hc⟩ := dominate G hr hG
  have hl : 0 ≤ L := le_trans (by positivity) hL
  have hkg : 2 ≤ k := by omega
  have h₁ := cap_le G hkg hl
  have h₂ := cap_multi_eq (colors n r hr) hkg hl
  have hLlow : 49/200 * (Fintype.card (Fin n) : ℝ)^2 ≤ L := by
    rw [Fintype.card_fin]
    linarith only [hL, sq_nonneg (n : ℝ)]
  have h₃ := shifted_correction G hk L hLlow
    c hc _ (colors_balanced n r hr)
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  simp only [← turan_colors n r hr]
  linarith only [h₁,h₂,h₃]

end CS
