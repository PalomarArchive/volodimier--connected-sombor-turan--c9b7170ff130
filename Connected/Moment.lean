module

public import Connected.Counts

@[expose] public section

/-!
Compare the exact score to the second moment by centering all weights
at the same real number. The error on the balanced graph is at most k/4
per connected set.
-/
noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} [Fintype V]
variable (G B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel B.Adj]

theorem centred_identity (k : ℕ) (s : ℝ) :
    2 * s * score G k = Q G k + m G k * s ^ 2 -
      ∑ a ∈ sets G k, (weight G a - s) ^ 2 := by
  unfold score Q m
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

theorem upper_weight {k : ℕ} (a : Finset V) (ha : a ∈ sets G k)
    (u : ℝ) (hu : 0 ≤ u) (hd : ∀ v, (G.degree v : ℝ) ≤ u) :
    weight G a ≤ Real.sqrt k * u := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc
    _ ≤ ∑ _ ∈ a, u^2 := sum_le_sum fun v _ => by gcongr; exact hd v
    _ = _ := by rw [sum_const, ((mem_sets_iff G).mp ha).1, nsmul_eq_mul]

theorem centred_le (k : ℕ) (z : ℝ) (hz : 1/2 ≤ z)
    (hd : ∀ v, z - 1/2 ≤ (B.degree v:ℝ) ∧ (B.degree v:ℝ) ≤ z + 1/2) :
    Q B k + (k:ℝ)*z^2*m B k - (Q G k + (k:ℝ)*z^2*m G k) - (k:ℝ)*m B k/4 ≤
      2 * (Real.sqrt k * z) * (score B k - score G k) := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have dev (a : Finset V) (ha : a ∈ sets B k) :
      (weight B a - Real.sqrt k * z) ^ 2 ≤ (k:ℝ) / 4 := by
    have hl : Real.sqrt k * (z - 1/2) ≤ weight B a := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hk]
      have h0 : 0 ≤ z - 1/2 := by linarith
      calc
        _ = ∑ _ ∈ a, (z - 1/2)^2 := by
          rw [sum_const, ((mem_sets_iff B).mp ha).1, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun v _ => by gcongr; exact (hd v).1
    have hu := upper_weight B a ha (z + 1/2) (by linarith) fun v => (hd v).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu), Real.sq_sqrt hk]
  have hB := sum_le_card_nsmul (sets B k)
    (fun a => (weight B a - Real.sqrt k * z)^2) ((k:ℝ)/4) dev
  rw [nsmul_eq_mul] at hB
  have hG : 0 ≤ ∑ a ∈ sets G k, (weight G a - Real.sqrt k * z)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_sub, centred_identity, centred_identity, mul_pow, Real.sq_sqrt hk]
  unfold m
  linarith only [hB, hG]

omit [DecidableRel G.Adj] in
theorem m_le (k : ℕ) : m G k ≤ N (Fintype.card V) k := by
  classical
  unfold m N sets
  apply Nat.cast_le.mpr
  exact (card_filter_le _ _).trans (by rw [card_powersetCard, card_univ])

theorem upper_score {n : ℕ} (hn : 3 ≤ n) (hv : Fintype.card V = n) (k : ℕ) :
    score G k ≤ Real.sqrt k * ((n:ℝ)-1) * N n k := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd (v : V) : (G.degree v:ℝ) ≤ (n:ℝ)-1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show G.degree v + 1 ≤ n from hv ▸ G.degree_lt_card_verts v)
  have he := sum_le_card_nsmul (sets G k) (weight G) (Real.sqrt k * ((n:ℝ)-1))
    (fun a ha => upper_weight G a ha _ (by linarith) hd)
  rw [nsmul_eq_mul, mul_comm] at he
  have hm := m_le G k
  rw [hv] at hm
  exact he.trans (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))

end CS
