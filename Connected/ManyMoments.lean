module

public import Connected.Edits
public import Connected.EdgeCube
public import Connected.Counts

@[expose] public section

/-!
# Gains from balancing a nearly balanced partition

For three or more parts, a small edge deficit forces every two parts
together to contain at most 73 percent of the vertices. The vertices
outside the two parts give extra terms in both degree moment gains.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r : ℕ}

private lemma balanced_third (d : Fin n → Fin r) (hd : Balanced (part d))
    (hr : 3 ≤ r) (i : Fin r) : (part d i : ℝ) ≤ (n:ℝ) / 3 + 1 := by
  have h : 3 * (part d i - 1) ≤ n := by
    calc
      _ ≤ r * (part d i - 1) := Nat.mul_le_mul_right _ hr
      _ = ∑ _j : Fin r, (part d i - 1) := by simp
      _ ≤ ∑ j, part d j := sum_le_sum fun j _ => Nat.sub_le_iff_le_add.mpr (hd _ _)
      _ = n := by rw [sum_part, Fintype.card_fin]
  have h' : (3:ℝ) * part d i ≤ (n:ℝ) + 3 := by
    exact_mod_cast (show 3 * part d i ≤ n + 3 by omega)
  linarith

private lemma cap_of_energy (c d : Fin n → Fin r) (hn : 72 ≤ n) (hr : 3 ≤ r)
    (hd : Balanced (part d))
    (he : ∑ i, ((part c i : ℝ) - part d i)^2 ≤ (n:ℝ)^2/2500) :
    ∀ i j, i ≠ j → part c i + part c j ≤ (73*n)/100 := by
  intro i j hij
  let f := fun l => (part c l : ℝ) - part d l
  have hp : (f i)^2 + (f j)^2 ≤ (n:ℝ)^2/2500 := by
    rw [← sum_pair (f := fun l => (f l)^2) hij]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans he
  have hsum : f i + f j ≤ 3 * (n:ℝ) / 100 := by
    have hu : (f i + f j)^2 ≤ (3 * (n:ℝ) / 100)^2 := by
      nlinarith only [hp, sq_nonneg (f i - f j), sq_nonneg (n:ℝ)]
    exact le_of_sq_le_sq hu (by positivity)
  have hn' : 72 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold f at hsum
  have h73 : ((part c i : ℝ) + part c j) * 100 ≤ 73 * (n:ℝ) := by
    linarith only [hsum, balanced_third d hd hr i, balanced_third d hd hr j, hn']
  exact Nat.le_div_iff_mul_le (by norm_num : 0 < 100) |>.mpr (by exact_mod_cast h73)

/-- Contribution of one part to a degree moment minus a multiple of the edge count. -/
private def penalized (n p : ℕ) (C : ℝ) (x : ℕ) : ℝ :=
  (x:ℝ) * (((n:ℝ)-x)^p - C/2 * ((n:ℝ)-x))

private lemma penalty_sum (c : Fin n → Fin r) (p : ℕ) (C : ℝ) :
    (∑ v, ((multi c).degree v : ℝ)^p) - C * edges (multi c) =
      ∑ i, penalized n p C (part c i) := by
  let f := fun d : ℕ => (d:ℝ)^p - C/2*d
  calc
    _ = ∑ v, f ((multi c).degree v) := by
      unfold f
      rw [sum_sub_distrib, ← mul_sum, edge_degree_sum]
      ring
    _ = _ := by
      rw [sum_multi, Fintype.card_fin]
      refine sum_congr rfl fun i _ => ?_
      have hl := single_le_sum (f := part c) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [sum_part, Fintype.card_fin] at hl
      unfold f penalized
      rw [Nat.cast_sub hl]

private lemma outside_two {x y : ℕ} (h : x+y ≤ (73*n)/100) :
    (27/100 : ℝ)*n ≤ (n:ℝ)-x-y := by
  have h' : ((x:ℝ) + y)*100 ≤ 73*(n:ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mp h
  linarith

private lemma square_gain (x y : ℕ) (hxy : y+2 ≤ x) (h : x+y ≤ (73*n)/100) :
    let φ := penalized n 2 (181/100 * (n:ℝ))
    φ x + φ y ≤ φ (x-1) + φ (y+1) := by
  have hx : (y:ℝ)+2 ≤ x := by exact_mod_cast hxy
  have hpos := mul_nonneg (by linarith : 0 ≤ (x:ℝ)-y-1)
    (show 0 ≤ (n:ℝ)+3*((n:ℝ)-x-y)-181/100*(n:ℝ) by linarith only [outside_two h])
  dsimp only [penalized]
  rw [Nat.cast_sub (show 1 ≤ x by omega)]
  push_cast
  linarith only [hpos]

private lemma cube_gain (x y : ℕ) (hxy : y+2 ≤ x) (h : x+y ≤ (73*n)/100) :
    let φ := penalized n 3 (10287/10000 * (n:ℝ)^2)
    φ x + φ y ≤ φ (x-1) + φ (y+1) := by
  have hx : (y:ℝ)+2 ≤ x := by exact_mod_cast hxy
  let u := (x:ℝ)-y-1
  let w := (n:ℝ)-x-y
  have hw : 27/100*(n:ℝ) ≤ w := outside_two h
  have hww := mul_self_le_mul_self (by positivity : 0 ≤ 27/100*(n:ℝ)) hw
  have hh : 0 ≤ u^2 + 1 + 3*w*((n:ℝ)+w) - 10287/10000*(n:ℝ)^2 := by
    nlinarith only [sq_nonneg u, hww, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)]
  have hpos := mul_nonneg (show 0 ≤ u by unfold u; linarith) hh
  unfold u w at hpos
  dsimp only [penalized]
  rw [Nat.cast_sub (show 1 ≤ x by omega)]
  push_cast
  linarith only [hpos]

private theorem moment_gain (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hr : 0 < r)
    (hd : ∀ v, G.degree v ≤ (multi c).degree v)
    (hcap : ∀ i j, i ≠ j → part c i + part c j ≤ (73*n)/100)
    (p : ℕ) (C : ℝ)
    (step : ∀ x y, y+2 ≤ x → x+y ≤ (73*n)/100 →
      penalized n p C x + penalized n p C y ≤
        penalized n p C (x-1) + penalized n p C (y+1)) :
    C * (edges (turanGraph n r)-edges (multi c)) ≤
      (∑ v, ((turanGraph n r).degree v : ℝ)^p) - ∑ v, (G.degree v : ℝ)^p := by
  let b := colors n r hr
  have h₁ : (∑ v, (G.degree v : ℝ)^p) ≤ ∑ v, ((multi c).degree v : ℝ)^p :=
    sum_le_sum fun v _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd v) _
  have h₂ := balance_sum_capped (part c) (part b) (sum_part c) (sum_part b)
    (colors_balanced _ _ _) hcap (penalized n p C) step
  rw [← penalty_sum, ← penalty_sum] at h₂
  have he : multi b = turanGraph n r := turan_colors _ _ _
  have hed : edges (multi b) = edges (turanGraph n r) := by congr 1
  simp only [edge_degree_eq he, hed] at h₂
  linarith only [h₁, h₂]

/-- In a nearly balanced partition, both moment gains control the deficit due
to imbalance alone. The bound also holds when the starting degrees are smaller. -/
theorem many_moments (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hn : 72 ≤ n) (hr : 3 ≤ r) (_hrn : r ≤ n)
    (hd : ∀ v, G.degree v ≤ (multi c).degree v)
    (hsmall : edges (turanGraph n r)-edges (multi c) ≤ (n:ℝ)^2/5000) :
    let δ := edges (turanGraph n r) - edges (multi c)
    (181/100:ℝ)*n*δ ≤ Z (turanGraph n r)-Z G ∧
      (10287/10000:ℝ)*(n:ℝ)^2*δ ≤ Q (turanGraph n r) 2-Q G 2 := by
  have hr' : 0 < r := by omega
  obtain ⟨d,hb,hE⟩ := balance_energy c hr'
  have hc := cap_of_energy c d hn hr hb (hE.trans (by linarith only [hsmall]))
  constructor
  · exact moment_gain G c hr' hd hc 2 _ square_gain
  · rw [Q_two, Q_two]
    exact moment_gain G c hr' hd hc 3 _ cube_gain

end CS
