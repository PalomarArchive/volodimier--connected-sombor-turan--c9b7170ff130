module

public import Connected.Distances
public import Connected.Edits
public import Connected.Moment
public import Connected.Uniqueness

@[expose] public section

/-!
# Stability from a linear lower bound on the loss

A near-optimal score forces a small edge deficit. A colouring witnessing
Füredi's deletion estimate then gives a balanced partition at small edit cost.
-/

noncomputable section
namespace CS
open SimpleGraph

/-- Substituting the edge deficit bound in the cost of balancing. -/
private theorem cost_of_deficit {n r ε t : ℝ} (hn : 1 ≤ n) (hr : 0 < r)
    (hε : 0 ≤ ε) (ht : t ≤ 2 * ε * (n - 1)^2) :
    3 * t + n * Real.sqrt (2*t/r) ≤ (6*ε + 2*Real.sqrt (ε/r)) * n^2 := by
  have hn' : 0 ≤ n := by linarith
  have ht' : t ≤ 2 * ε * n^2 :=
    ht.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hs : Real.sqrt (2*t/r) ≤ 2 * Real.sqrt (ε/r) * n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hε hr.le)]
    calc
      _ ≤ 2 * (2 * ε * n^2) / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by norm_num)) hr.le
      _ = _ := by ring
  linarith only [ht', mul_le_mul_of_nonneg_left hs hn']

/-- The gap estimate bounds the edit costs in terms of the score deficit. The first
graph witness deletes edges only. The second allows additions and deletions. -/
theorem stability_of_gap {n r k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hn : 3 ≤ n) (hr : 2 ≤ r) (_hrn : r ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hG : G.CliqueFree (r+1)) (hε : 0 ≤ ε)
    (hnear : (1-ε) * score (turanGraph n r) k ≤ score G k)
    (hgap : Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) *
      (edges (turanGraph n r) - edges G) ≤ score (turanGraph n r) k - score G k) :
    let t := edges (turanGraph n r) - edges G
    t ≤ 2 * ε * ((n:ℝ)-1)^2 ∧
    (∃ H : SimpleGraph (Fin n), ∃ _inst : DecidableRel H.Adj,
      H ≤ G ∧ H.Colorable r ∧ edges G - edges H ≤ t) ∧
    (∃ T : SimpleGraph (Fin n), ∃ _inst : DecidableRel T.Adj,
      Nonempty (T ≃g turanGraph n r) ∧
      editDist G T ≤ 3*t + (n:ℝ)*Real.sqrt (2*t/r) ∧
      editDist G T ≤ (6*ε + 2*Real.sqrt (ε/r)) * (n:ℝ)^2) := by
  let t := edges (turanGraph n r) - edges G
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hr' : 0 < r := by omega
  have ht : t ≤ 2 * ε * ((n:ℝ)-1)^2 := by
    apply le_of_mul_le_mul_left _ (gap_constant_pos n k hn hk hkn)
    refine hgap.trans ?_
    have hupper := upper_score (turanGraph n r) hn (Fintype.card_fin n) k
    calc
      _ ≤ ε * (Real.sqrt k * ((n:ℝ)-1) * N n k) := by
        linarith only [hnear, mul_le_mul_of_nonneg_left hupper hε]
      _ = _ := by
        have hne := ne_of_gt (sub_pos.mpr hn')
        field_simp
  refine ⟨ht, delete_witness G hr' hG, ?_⟩
  obtain ⟨c,hc⟩ := deletion G hr' hG
  obtain ⟨d,hd,hcost⟩ := edits G hr' c hc
  obtain ⟨T,inst,hiso,heq⟩ := edit_witness G hr' d hd
  refine ⟨T,inst,hiso,?_⟩
  have hbound : editDist G T ≤ 3*t + (n:ℝ)*Real.sqrt (2*t/r) := by
    rw [heq]
    unfold t
    linarith only [hcost]
  exact ⟨hbound, hbound.trans (cost_of_deficit hn'.le (by exact_mod_cast hr') hε ht)⟩

end CS
