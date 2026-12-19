module

public import Connected.EdgeCube
public import Connected.Moment
public import Connected.SharpPairs

@[expose] public section

/-!
# Connected pairs

The extremal graph for two colours has a common edge weight, so the exact
centred identity applies with zero penalty. For at least three colours the
degree lower bound and the third moment comparison absorb the penalty.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r : ℕ}

private lemma pair_coeff (hn : 3 ≤ n) :
    Real.sqrt 2 * N n 2 / (2 * ((n:ℝ)-1)) = Real.sqrt 2 * n / 4 := by
  have he : (2 : ℝ) * N n 2 = (n:ℝ) * ((n-1 : ℕ) : ℝ) := by
    unfold N
    exact_mod_cast Nat.two_mul_choose_two n
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at he
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  apply (div_eq_iff (by linarith)).mpr
  linear_combination Real.sqrt 2 / 2 * he

private lemma uniform_two_weight (B : SimpleGraph (Fin n)) [inst : DecidableRel B.Adj]
    (c : Fin n → Fin 2) (he : B = multi c) :
    ∃ s : ℝ, Real.sqrt 2 * n / 2 ≤ s ∧ ∀ a ∈ sets B 2, weight B a = s := by
  subst B
  rw [show inst = instDecidableRelAdjMulti c from Subsingleton.elim _ _]
  refine ⟨Real.sqrt ((part c 0 : ℝ)^2 + (part c 1 : ℝ)^2), ?_, fun _ h => weight_multi_two c h⟩
  have hs := parts_two c
  rw [Fintype.card_fin] at hs
  have he : (part c 0 : ℝ) + part c 1 = n := by exact_mod_cast hs
  apply Real.le_sqrt_of_sq_le
  rw [← he, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [sq_nonneg ((part c 0 : ℝ) - part c 1)]

private lemma pair_aux (n z E t : ℝ)
    (hn : 3 ≤ n) (hz : (4*n-1)/6 ≤ z)
    (he : 2*E ≤ n*(z+1/2)) (ht : 1 ≤ t) :
    n * z * t ≤ (2*z^2+2) * t - E/2 := by
  have hz' : 0 ≤ z := by linarith
  have hc : n*(z+1/2)/4 ≤ 2*z^2+2 - n*z := by
    have hu : 0 ≤ z - (4*n-1)/6 := by linarith
    have hv : 0 ≤ 144*(z + (4*n-1)/6) - 90*n := by linarith
    nlinarith only [mul_nonneg hu hv, sq_nonneg (2*n - 13/2)]
  have hn0 : 0 ≤ n := by linarith
  have hp : 0 ≤ 2*z^2+2 - n*z := le_trans (by positivity) hc
  linarith only [he, hc, mul_le_mul_of_nonneg_right ht hp]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma pair_Q (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    2 * (edges (turanGraph n r) - edges G) ≤ Q (turanGraph n r) 2 - Q G 2 := by
  rw [Q_two, Q_two]
  exact degree_cube_gap G hr hG

private lemma pair_bipartite (hn : 3 ≤ n) (hG : G.CliqueFree 3)
    (ht : 1 ≤ edges (turanGraph n 2) - edges G) :
    Real.sqrt 2 * n / 4 * (edges (turanGraph n 2) - edges G) ≤
      score (turanGraph n 2) 2 - score G 2 := by
  let B := turanGraph n 2
  obtain ⟨s,hs,hw⟩ := uniform_two_weight B _ (turan_colors n 2 (by decide)).symm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hB : ∑ a ∈ sets B 2, (weight B a - s)^2 = 0 := by
    exact sum_eq_zero fun a ha => by rw [hw a ha]; ring
  have hG' : 0 ≤ ∑ a ∈ sets G 2, (weight G a - s)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hQ := pair_Q G (by decide : 0 < 2) hG
  have ht' : 1 ≤ edges B - edges G := ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  calc
    _ = s * (Real.sqrt 2 * n / 2) * (edges B - edges G) := by unfold B; ring
    _ ≤ s * s * (edges B - edges G) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hs'.le) (by linarith)
    _ ≤ 2*s * (score B 2 - score G 2) := by
      rw [mul_sub (2*s), centred_identity B, centred_identity G, hB, m_two, m_two]
      change 2 * (edges B - edges G) ≤ Q B 2 - Q G 2 at hQ
      linarith only [ht', hG', hQ]

private lemma pair_many (hn : 3 ≤ n) (hr : 3 ≤ r) (hG : G.CliqueFree (r+1))
    (ht : 1 ≤ edges (turanGraph n r) - edges G) :
    Real.sqrt 2 * n / 4 * (edges (turanGraph n r) - edges G) ≤
      score (turanGraph n r) 2 - score G 2 := by
  let B := turanGraph n r
  obtain ⟨z,hz,hd⟩ := edge_z_exists hn hr
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz' : 1/2 ≤ z := by linarith
  have hzpos : 0 < z := by linarith
  have hB : 2 * edges B ≤ n * (z+1/2) := by
    rw [← edge_degree_sum]
    simpa only [nsmul_eq_mul, card_univ, Fintype.card_fin] using
      sum_le_card_nsmul univ (fun v => (B.degree v : ℝ)) (z + 1/2) (fun v _ => (hd v).2)
  have hQ := pair_Q G (show 0 < r by omega) hG
  change 2 * (edges B - edges G) ≤ Q B 2 - Q G 2 at hQ
  have hm := centred_le G B 2 z hz' hd
  rw [m_two, m_two] at hm
  push_cast at hm
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (Real.sqrt 2 * z) by positivity)
  calc
    _ = (n:ℝ) * z * (edges B - edges G) := by
      change 2 * (Real.sqrt 2 * z) * (Real.sqrt 2 * n / 4 * (edges B - edges G)) = _
      linear_combination (z*n*(edges B - edges G)/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    _ ≤ (2*z^2+2) * (edges B - edges G) - edges B/2 :=
      pair_aux n z _ _ hn' hz hB ht
    _ ≤ 2 * (Real.sqrt 2 * z) * (score B 2 - score G 2) := by linarith only [hm, hQ]

/-- The quantitative bound on the ordinary Sombor index for a positive edge deficit. -/
theorem gap_two (hn : 3 ≤ n) (hr : 2 ≤ r) (_hrn : r ≤ n)
    (hG : G.CliqueFree (r+1)) (ht : 1 ≤ edges (turanGraph n r) - edges G) :
    Real.sqrt (2:ℝ) * N n 2 / (2 * ((n:ℝ)-1)) * (edges (turanGraph n r) - edges G) ≤
      score (turanGraph n r) 2 - score G 2 := by
  rw [pair_coeff hn]
  rcases hr.eq_or_lt with h | h
  · subst r
    exact pair_bipartite G hn hG ht
  · exact pair_many G hn h hG ht

/-- The bipartite Turán degrees lie within half a unit of half the order. -/
theorem edge_z_two (v : Fin n) :
    (n:ℝ)/2 - 1/2 ≤ ((turanGraph n 2).degree v:ℝ) ∧
      ((turanGraph n 2).degree v:ℝ) ≤ (n:ℝ)/2+1/2 := by
  let c := colors n 2 (by decide)
  have he : multi c = turanGraph n 2 := turan_colors _ _ _
  have hs := parts_two c
  rw [Fintype.card_fin] at hs
  have hb : Balanced (part c) := colors_balanced n 2 _
  have h0 := hb 0 1
  have h1 := hb 1 0
  have hd : (turanGraph n 2).degree v = n - part c (c v) := by
    simpa only [edge_degree_eq he, Fintype.card_fin] using multi_degree c v
  have ht : n ≤ 2*(turanGraph n 2).degree v + 1 ∧ 2*(turanGraph n 2).degree v ≤ n+1 := by
    have hu : c v = 0 ∨ c v = 1 := by generalize c v = i; fin_cases i <;> decide
    rcases hu with hu | hu <;> rw [hu] at hd <;> omega
  have h' : (n:ℝ) ≤ 2*((turanGraph n 2).degree v:ℝ) + 1 ∧
      2*((turanGraph n 2).degree v:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast ht
  constructor <;> linarith only [h'.1, h'.2]

end CS
