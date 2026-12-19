module

public import Connected.Gap

@[expose] public section

/-!
# Recover the imbalance of three or more parts

When the score is close to optimal, the moment gains obtained while
balancing the parts bound their edge deficit. Keeping this contribution
separate from missing edges gives a sharper edit estimate.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r k : ℕ}

private lemma many_degree_cap (hn : 72 ≤ n) (hr : 3 ≤ r) (v : Fin n) :
    ((turanGraph n r).degree v : ℝ) ≤ (1 - 1/(r:ℝ) + 1/60) * n := by
  let c := colors n r (by omega)
  let a := part c (c v)
  have hc : Balanced (part c) := colors_balanced n r _
  have hs : n ≤ r * (a + 1) := by
    simpa only [sum_part, Fintype.card_fin, card_univ, smul_eq_mul] using
      sum_le_card_nsmul univ (part c) (a + 1) (fun i _ => hc i (c v))
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ha : (n:ℝ)/r ≤ a + 1 := by
    rw [div_le_iff₀ hr', mul_comm]
    exact_mod_cast hs
  have he : multi c = turanGraph n r := turan_colors _ _ _
  have hd : (turanGraph n r).degree v = n - a := by
    simpa only [edge_degree_eq he, Fintype.card_fin]
      using multi_degree c v
  have han : a ≤ n := by
    simpa only [sum_part, Fintype.card_fin] using
      single_le_sum (f := part c) (fun _ _ => Nat.zero_le _) (mem_univ (c v))
  rw [hd, Nat.cast_sub han]
  have hn' : 72 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [add_mul, sub_mul, div_mul_eq_mul_div, one_mul]
  linarith only [hn',ha]

private lemma many_centre (hn : 72 ≤ n) (hr : 3 ≤ r) :
    ∃ z : ℝ, (65/100:ℝ)*n ≤ z ∧ z ≤ (1-1/(r:ℝ)+1/60)*n ∧
      ∀ v, z - 1/2 ≤ ((turanGraph n r).degree v:ℝ) ∧
        ((turanGraph n r).degree v:ℝ) ≤ z + 1/2 := by
  obtain ⟨z,hlo,hd⟩ := edge_z_exists (by omega : 3 ≤ n) hr
  let u := (1-1/(r:ℝ)+1/60)*n
  have hn' : 72 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have ha : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hr'
  have hu : (65/100:ℝ)*n ≤ u :=
    mul_le_mul_of_nonneg_right (by linarith only [ha]) (Nat.cast_nonneg _)
  refine ⟨min z u, le_min (by linarith only [hn',hlo]) hu, min_le_right _ _, ?_⟩
  intro v
  constructor
  · linarith only [(hd v).1, min_le_left z u]
  · rw [← min_add_add_right]
    exact le_min (hd v).2 ((many_degree_cap hn hr v).trans (by unfold u; linarith))

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma many_upper (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    {ε z u : ℝ} (he : 0 ≤ ε) (hz : 0 ≤ z) (hu : z ≤ u)
    (hd : ∀ v, (B.degree v:ℝ) ≤ u)
    (hnear : (1-ε)*score B k ≤ score G k) :
    2 * (Real.sqrt k * z) * (score B k - score G k) ≤
      2 * (k:ℝ) * N n k * u^2 * ε := by
  have hu' := hz.trans hu
  have hs := sum_le_card_nsmul (sets B k) (weight B) (Real.sqrt k * u)
    (fun a ha => upper_weight B a ha u hu' hd)
  rw [nsmul_eq_mul] at hs
  have hm := m_le B k
  rw [Fintype.card_fin] at hm
  have hb : score B k ≤ N n k * (Real.sqrt k * u) :=
    hs.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hN : 0 ≤ N n k := by unfold N; positivity
  calc
    _ ≤ 2 * (Real.sqrt k * z) * (ε * (N n k * (Real.sqrt k * u))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hnear, mul_le_mul_of_nonneg_left hb he]
    _ ≤ 2 * (Real.sqrt k * u) * (ε * (N n k * (Real.sqrt k * u))) := by gcongr
    _ = _ := by
      linear_combination 2 * u^2 * ε * N n k * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)

private lemma many_pairs (hn : 72 ≤ n) {δ z : ℝ}
    (hδ : 1 ≤ δ) (ht : δ ≤ edges (turanGraph n r)-edges G)
    (hQ : (10287/10000:ℝ)*(n:ℝ)^2*δ ≤ Q (turanGraph n r) 2-Q G 2)
    (hz : (65/100:ℝ)*n ≤ z)
    (hd : ∀ v, z - 1/2 ≤ ((turanGraph n r).degree v:ℝ) ∧
      ((turanGraph n r).degree v:ℝ) ≤ z + 1/2) :
    (155/100:ℝ) * (2:ℕ) * N n 2 * δ ≤
      2 * (Real.sqrt (2:ℕ) * z) * (score (turanGraph n r) 2 - score G 2) := by
  let B := turanGraph n r
  have hn' : 72 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ δ := by linarith only [hδ]
  have hN : 2 * N n 2 ≤ (n:ℝ)^2 := by
    have H : (2 : ℝ) * N n 2 = (n:ℝ) * ((n-1 : ℕ) : ℝ) := by
      unfold N
      exact_mod_cast Nat.two_mul_choose_two n
    rw [H, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith only [hn']
  have hb : 2 * edges B ≤ (n:ℝ)^2 := by
    have hh := m_le B 2
    rw [m_two, Fintype.card_fin] at hh
    linarith only [hN, hh]
  have hm := centred_le G B 2 z (by linarith only [hn',hz]) hd
  rw [m_two, m_two] at hm
  have hprod : ((65/100:ℝ)*n)^2 * δ ≤ z^2 * (edges B - edges G) :=
    mul_le_mul (by gcongr) ht h0 (sq_nonneg _)
  change (10287/10000:ℝ)*(n:ℝ)^2*δ ≤ Q B 2-Q G 2 at hQ
  change _ ≤ 2 * (Real.sqrt (2:ℕ) * z) * (score B 2 - score G 2)
  push_cast at hm ⊢
  linarith only [hm, hQ, hprod, hb, mul_le_mul_of_nonneg_right hN h0,
    mul_le_mul_of_nonneg_left hδ (sq_nonneg (n:ℝ)), sq_nonneg (n:ℝ)]

private lemma many_large (hn : 72 ≤ n) (hr : 3 ≤ r) (hk : 3 ≤ k)
    (hf : G.CliqueFree (r+1)) {δ z : ℝ} (hδ : 1 ≤ δ)
    (hZ : (181/100:ℝ)*n*δ ≤ Z (turanGraph n r)-Z G)
    (hz : (65/100:ℝ)*n ≤ z)
    (hd : ∀ v, z - 1/2 ≤ ((turanGraph n r).degree v:ℝ) ∧
      ((turanGraph n r).degree v:ℝ) ≤ z + 1/2) :
    (155/100:ℝ) * k * N n k * δ ≤
      2 * (Real.sqrt k * z) * (score (turanGraph n r) k - score G k) := by
  have hn' : 72 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz' : (n:ℝ)/2 ≤ z := by linarith only [hn',hz]
  have hφ := phi_gap G (show 0 < r by omega) hk hf (z^2)
    (by nlinarith only [sq_le_sq' (show -z ≤ (n:ℝ)/2 by linarith) hz'])
  have hA : 0 ≤ N (n-1) (k-1) := by unfold N; positivity
  have hs := centred_le G _ k z (by linarith only [hn',hz]) hd
  have hm := m_le (turanGraph n r) k
  rw [Fintype.card_fin] at hm
  have hc : (181/100:ℝ) * k * N n k * δ ≤
      N (n-1) (k-1) * (Z (turanGraph n r)-Z G) := by
    calc
      _ = N (n-1) (k-1) * ((181/100:ℝ)*n*δ) := by
        linear_combination -(181/100)*δ * choose_mul (by omega : 3 ≤ n) hk
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ hA
  have hKN : 0 ≤ (k:ℝ) * N n k := by unfold N; positivity
  linarith only [hs,hc.trans hφ,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hδ hKN,hKN]

/-- For at least three classes, the moment gains from balancing bound
the imbalance δ directly. Only positive integer deficits need this estimate. -/
theorem many_score {ε δ : ℝ} (hn : 72 ≤ n) (hr : 3 ≤ r) (_hrn : r ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hf : G.CliqueFree (r+1)) (he : 0 ≤ ε)
    (hnear : (1-ε)*score (turanGraph n r) k ≤ score G k)
    (hδ : 1 ≤ δ) (ht : δ ≤ edges (turanGraph n r)-edges G)
    (hZ : (181/100:ℝ)*n*δ ≤ Z (turanGraph n r)-Z G)
    (hQ : (10287/10000:ℝ)*(n:ℝ)^2*δ ≤ Q (turanGraph n r) 2-Q G 2) :
    δ ≤ (2/(155/100):ℝ)*(1-1/(r:ℝ)+1/60)^2 * ε * (n:ℝ)^2 := by
  obtain ⟨z,hlo,hhi,hd⟩ := many_centre hn hr
  have hz : 0 ≤ z := le_trans (by positivity) hlo
  have hl : (155/100:ℝ) * k * N n k * δ ≤
      2 * (Real.sqrt k * z) * (score (turanGraph n r) k - score G k) := by
    rcases hk.eq_or_lt with h|h
    · subst k
      exact many_pairs G hn hδ ht hQ hlo hd
    · exact many_large G hn hr h hf hδ hZ hlo hd
  have hu := many_upper G (turanGraph n r) he hz hhi (many_degree_cap hn hr) hnear
  have hpos : 0 < (155/100:ℝ) * k * N n k := by
    have hk' : 0 < k := by omega
    have hc := Nat.choose_pos hkn
    unfold N
    positivity
  apply le_of_mul_le_mul_left _ hpos
  exact (hl.trans hu).trans_eq (by ring)

end CS
