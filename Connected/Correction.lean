module

public import Connected.Balance

@[expose] public section

/-!
# The correction for sets missing every neighbour

Increasing the degrees can only reduce the correction. In a complete
multipartite graph each part contributes a convex function of its size,
so balancing the parts reduces it further.

We prove the estimates for centres slightly below the midpoint as well.
The stronger hypotheses in the original lemmas remain convenient for the
uniform score gap, while the shifted bound is used for sharp stability.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

/-- Rearranging Pascal's identity avoids a truncated difference when `j < i`. -/
private theorem choose_next (j i : ℕ) :
    ((j.choose (i + 1)) : ℝ) * (i + 1 : ℝ) =
      (j.choose i : ℝ) * ((j : ℝ) - i) := by
  have h : (((j + 1 : ℕ) : ℝ) * j.choose i) =
      (((j+1).choose (i+1) : ℕ) : ℝ) * (↑(i+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq j i
  rw [Nat.choose_succ_succ'] at h
  push_cast at h
  linarith only [h]

private theorem choose_next_le (j i : ℕ) {u : ℕ} (hu : u ≤ i + 1) :
    (u : ℝ) * j.choose (i + 1) ≤ (j : ℝ) * j.choose i := by
  have h : (u : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hu
  linarith only [choose_next j i, mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) (j.choose (i + 1))),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) (j.choose i))]

private theorem correction_step {n i d : ℕ} (hi : 1 ≤ i) {L : ℝ}
    (hL : 49/200 * (n : ℝ)^2 ≤ L) (hd : d + 1 < n) :
    b n (i + 2) L (d + 1) ≤ b n (i + 2) L d := by
  let j := n - 1 - (d + 1)
  have hj : (j : ℝ) + ((d : ℝ) + 2) ≤ n := by
    exact_mod_cast (show j + (d+2) ≤ n by unfold j; omega)
  have hj' : (d + 1 : ℝ) * j ≤ (d : ℝ)^2 + L := by
    linarith only [hL, sq_nonneg (4 * (d + 1 : ℝ) - (n + 1 : ℝ)),
      sq_nonneg ((n : ℝ) - 2), sq_nonneg (n : ℝ),
      mul_le_mul_of_nonneg_left hj (show 0 ≤ (d + 1 : ℝ) by positivity)]
  have he : (2 * (d : ℝ) + 1) * (j.choose (i+1) : ℝ) ≤
      ((d : ℝ)^2 + L) * (j.choose i : ℝ) := by
    have hc := choose_next_le j i (u := 2) (by omega)
    norm_num at hc
    linarith only [mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α := ℝ) (j.choose i)),
      mul_le_mul_of_nonneg_left hc (show 0 ≤ (d + 1 : ℝ) by positivity),
      Nat.cast_nonneg (α := ℝ) (j.choose (i+1))]
  unfold b
  rw [show i + 2 - 1 = i + 1 by omega, show n - 1 - d = j + 1 by unfold j; omega,
    Nat.choose_succ_succ']
  push_cast
  change (((d : ℝ) + 1)^2 + L) * (j.choose (i+1) : ℝ) ≤ _
  linarith only [he]

/-- Monotonicity of the correction in the degree on its full graph-theoretic range. -/
theorem shifted_antitone {n k d D : ℕ} (hk : 3 ≤ k) {L : ℝ}
    (hL : 49/200 * (n : ℝ)^2 ≤ L) (hd : d ≤ D) (hD : D < n) :
    b n k L D ≤ b n k L d := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  have hi : 1 ≤ i := by omega
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact (correction_step hi hL hD).trans (ih (by omega))

/-- The midpoint condition implies the relaxed monotonicity bound. -/
theorem correction_antitone {n k d D : ℕ} (hk : 3 ≤ k) {L : ℝ}
    (hL : (n : ℝ)^2 / 4 ≤ L) (hd : d ≤ D) (hD : D < n) :
    b n k L D ≤ b n k L d := by
  exact shifted_antitone hk (by linarith only [hL, sq_nonneg (n : ℝ)]) hd hD

/-- The nonnegative second difference in the case of triples, where the
positive contribution from the final binomial term is needed. -/
private theorem correction_three {p L : ℝ} (j : ℕ) (hp : 0 ≤ p)
    (hL : 49/200 * (p + j + 2)^2 ≤ L) :
    0 ≤ (p^2 + L) * (j.choose 1 : ℝ) -
        (4*p + 2) * (j.choose 2 : ℝ) + 2 * (j.choose 3 : ℝ) := by
  have h : 0 ≤ p^2 + L - (2*p + 1) * ((j : ℝ) - 1) +
      ((j : ℝ) - 1) * ((j : ℝ) - 2) / 3 := by
    linarith only [hL, hp, sq_nonneg (p - 61*(j : ℝ)/100),
      sq_nonneg ((j : ℝ) - 9/2), sq_nonneg p, sq_nonneg (j : ℝ)]
  have h1 := choose_next j 1
  have h2 := choose_next j 2
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd] at h1 h2
  refine (mul_nonneg h (Nat.cast_nonneg (α := ℝ) (j.choose 1))).trans_eq ?_
  linear_combination ((2*p + 1) - ((j : ℝ) - 2)/3) * h1 - 2/3 * h2

private theorem correction_poly {p L : ℝ} (j i : ℕ) (hi : 1 ≤ i) (hp : 0 ≤ p)
    (hL : 49/200 * (p + j + 2)^2 ≤ L) :
    0 ≤ (p^2 + L) * (j.choose i : ℝ) -
        (4*p + 2) * (j.choose (i+1) : ℝ) + 2 * (j.choose (i+2) : ℝ) := by
  by_cases he : i = 1
  · subst i
    exact correction_three j hp hL
  have h : (4*p + 2) * (j : ℝ) ≤ 3 * (p^2 + L) := by
    linarith only [hL, hp, sq_nonneg (p - 3*(j : ℝ)/8), sq_nonneg p, sq_nonneg (j : ℝ),
      Nat.cast_nonneg (α := ℝ) j]
  have hc := choose_next_le j i (u := 3) (by omega)
  norm_num at hc
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (j.choose i)),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*p+2 by positivity),
    Nat.cast_nonneg (α := ℝ) (j.choose (i+2))]

private def corrPart (n k : ℕ) (L : ℝ) (a : ℕ) : ℝ :=
  (((n : ℝ) - a)^2 + L) * (a.choose k : ℝ)

/-- The first differences of a part contribution are nondecreasing. -/
private theorem corrPart_convex {n k : ℕ} (hk : 3 ≤ k) {L : ℝ}
    (hL : 49/200 * (n : ℝ)^2 ≤ L) (j : ℕ) (hj : j+2 ≤ n) :
    corrPart n k L (j+1) - corrPart n k L j ≤
      corrPart n k L (j+2) - corrPart n k L (j+1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  let p := (n : ℝ) - j - 2
  have hp : 0 ≤ p := by
    have hj' : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj
    unfold p
    linarith
  have he := correction_poly j i (by omega) hp (L := L)
    (by rw [show p + j + 2 = (n : ℝ) by unfold p; ring]; exact hL)
  unfold p at he
  unfold corrPart
  rw [Nat.choose_succ_succ' (j+1) (i+1), Nat.choose_succ_succ' j i,
    Nat.choose_succ_succ' j (i+1)]
  push_cast
  linarith only [he]

private theorem corrPart_transfer {n k : ℕ} (hk : 3 ≤ k) {L : ℝ}
    (hL : 49/200 * (n : ℝ)^2 ≤ L) (x y : ℕ) (hxy : y+2 ≤ x) (h : x+y ≤ n) :
    -corrPart n k L x + -corrPart n k L y ≤
      -corrPart n k L (x-1) + -corrPart n k L (y+1) := by
  have monotone (z : ℕ) (hz : y ≤ z) (hz' : z+1 ≤ n) :
      corrPart n k L (y+1) - corrPart n k L y ≤
        corrPart n k L (z+1) - corrPart n k L z := by
    induction hz with
    | refl => exact le_rfl
    | step hstep ih => exact (ih (by omega)).trans (corrPart_convex hk hL _ hz')
  have hm := monotone (x-1) (by omega) (by omega)
  rw [show x-1+1 = x by omega] at hm
  linarith only [hm]

private theorem corrPart_eq {n k a : ℕ} (hk : 3 ≤ k) (L : ℝ) (ha : a ≤ n) :
    (a : ℝ) * b n k L (n-a) = (k : ℝ) * corrPart n k L a := by
  have hid : (a : ℝ) * (↑((a-1).choose (k-1)) : ℝ) =
      (a.choose k : ℝ) * k := by
    have H : a * (a-1).choose (k-1) = a.choose k * k := by
      cases a with
      | zero => simp [Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
      | succ q =>
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
        exact Nat.add_one_mul_choose_eq q i
    exact_mod_cast H
  unfold b corrPart
  rw [Nat.cast_sub ha, show n-1-(n-a) = a-1 by omega]
  linear_combination (((n : ℝ) - a)^2 + L) * hid

private theorem corrPart_sum {V : Type} [Fintype V] {k r : ℕ} (hk : 3 ≤ k) (L : ℝ)
    (c : V → Fin r) :
    (∑ v, b (Fintype.card V) k L ((multi c).degree v)) =
      (k : ℝ) * ∑ i, corrPart (Fintype.card V) k L (part c i) := by
  rw [sum_multi c (b (Fintype.card V) k L), mul_sum]
  refine sum_congr rfl fun i _ => corrPart_eq hk L ?_
  exact (card_filter_le _ _).trans_eq card_univ

/-- Among all clique-free competitors admitting a degree-dominating coloring
`c`, every balanced coloring `d` minimizes the correction in the incidence bound. -/
theorem shifted_correction {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r k : ℕ} (hk : 3 ≤ k) (L : ℝ) (hL : 49/200 * (Fintype.card V : ℝ)^2 ≤ L)
    (c : V → Fin r) (hc : ∀ v, G.degree v ≤ (multi c).degree v)
    (d : V → Fin r) (hd : Balanced (part d)) :
    (∑ v, b (Fintype.card V) k L ((multi d).degree v)) ≤
      ∑ v, b (Fintype.card V) k L (G.degree v) := by
  calc
    _ ≤ ∑ v, b (Fintype.card V) k L ((multi c).degree v) := by
      rw [corrPart_sum hk L d, corrPart_sum hk L c]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
      have h := balance_sum _ _ (sum_part c) (sum_part d) hd
        (fun a => -corrPart (Fintype.card V) k L a) (corrPart_transfer hk hL)
      simpa only [sum_neg_distrib, neg_le_neg_iff] using h
    _ ≤ _ := sum_le_sum fun v _ =>
      shifted_antitone hk hL (hc v) ((multi c).degree_lt_card_verts v)

/-- Balanced correction bound for the original midpoint hypothesis. -/
theorem correction {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r k : ℕ} (hk : 3 ≤ k) (L : ℝ) (hL : (Fintype.card V : ℝ)^2/4 ≤ L)
    (c : V → Fin r) (hc : ∀ v, G.degree v ≤ (multi c).degree v)
    (d : V → Fin r) (hd : Balanced (part d)) :
    (∑ v, b (Fintype.card V) k L ((multi d).degree v)) ≤
      ∑ v, b (Fintype.card V) k L (G.degree v) := by
  exact shifted_correction G hk L (by linarith only [hL, sq_nonneg (Fintype.card V : ℝ)]) c hc d hd

end CS
