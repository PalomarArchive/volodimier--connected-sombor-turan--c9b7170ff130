module

public import Connected.Whole
public import Connected.TwoEdits

@[expose] public section

/-!
# Sharpness at each fixed tolerance

Take an even order n = 2a and move j = floor(nR) vertices from one
part of a balanced bipartition to the other. The full-set score meets
the prescribed tolerance. Rounding down costs less than one vertex,
so arbitrarily large orders defeat any coefficient below R(1−R).
-/

noncomputable section
namespace CS
open SimpleGraph

private lemma choose_imbalance (R C : ℝ) (hR : 0 ≤ R) (hhalf : R < 1/2)
    (hC : C < R*(1-R)) (M : ℕ) :
    ∃ a j : ℕ, M ≤ 2*a ∧ 2 ≤ a ∧ j < a ∧ (j:ℝ) ≤ 2*a*R ∧
      C*(2*(a:ℝ))^2 < (j:ℝ)*(2*a-j) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max (max 2 (M:ℝ)) (1/(R*(1-R)-C)))
  obtain ⟨ha', hmargin⟩ := max_lt_iff.mp ha
  have ha2 : 2 ≤ a := by exact_mod_cast (max_lt_iff.mp ha').1.le
  have haM : M ≤ a := by exact_mod_cast (max_lt_iff.mp ha').2.le
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hscale := (div_lt_iff₀ (sub_pos.mpr hC)).mp hmargin
  let j := ⌊2 * (a:ℝ) * R⌋₊
  have hj : (j:ℝ) ≤ 2*a*R := Nat.floor_le (by positivity)
  have hja : (j:ℝ) < a := by linarith only [hj, mul_lt_mul_of_pos_left hhalf ha0]
  have hround : 2*(a:ℝ)*R < j+1 := Nat.lt_floor_add_one _
  refine ⟨a, j, by omega, ha2, by exact_mod_cast hja, hj, ?_⟩
  have hlinear : C * (2*(a:ℝ)) < j * (1-R) := by
    linarith only [hscale, hR, mul_lt_mul_of_pos_right hround (by linarith : 0 < 1-R)]
  calc
    _ = C * (2*(a:ℝ)) * (2*a) := by ring
    _ < (j:ℝ) * (1-R) * (2*a) := mul_lt_mul_of_pos_right hlinear (by positivity)
    _ = (j:ℝ) * (2*a - 2*a*R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hj _) (Nat.cast_nonneg j)

private lemma full_score_near {a j ε R : ℝ} (ha : 0 ≤ a) (hj : 0 ≤ j)
    (hjR : j ≤ 2*a*R) (heq : 4*R^2 = 2*ε-ε^2) :
    (1-ε)*Real.sqrt (2*a*a^2) ≤ Real.sqrt (2*a*(a^2-j^2)) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hs : j^2 ≤ (2*a*R)^2 := sq_le_sq' (by linarith) hjR
  have h : (1-ε)^2*a^2 ≤ a^2-j^2 := by
    linarith only [hs, congrArg (fun x : ℝ => a^2*x) heq]
  linarith only [mul_le_mul_of_nonneg_left h ha]

/-- Every smaller proposed relative edit bound fails at the very same
tolerance, already for triangle-free graphs with k = n of arbitrarily large order. -/
theorem optimal_profile (ε C : ℝ) (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hC : C < (Real.sqrt (2*ε-ε^2)/2)*(1-Real.sqrt (2*ε-ε^2)/2)) (M : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), M ≤ n ∧ 3 ≤ n ∧
      G.CliqueFree 3 ∧ (1-ε)*score (turanGraph n 2) n ≤ score G n ∧
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        Nonempty (T ≃g turanGraph n 2) → C*(n:ℝ)^2 < editDist G T := by
  let R := Real.sqrt (2*ε-ε^2)/2
  have hR : 0 ≤ R := by unfold R; positivity
  have hrad : 0 ≤ 2*ε-ε^2 := by nlinarith
  have heq : 4*R^2 = 2*ε-ε^2 := by
    unfold R
    rw [div_pow, Real.sq_sqrt hrad]
    ring
  have hhalf : R < 1/2 := by
    have := (Real.sqrt_lt hrad (by norm_num : (0:ℝ) ≤ 1)).mpr (by nlinarith)
    unfold R
    linarith
  obtain ⟨a,j,hm,ha,hj,hjR,hd⟩ := choose_imbalance R C hR hhalf hC M
  obtain ⟨c,hf,h0,hg,hb⟩ := whole_example a j ha hj
  refine ⟨2*a, multi c, inferInstance, hm, by omega, hf, ?_, ?_⟩
  · rw [hg, hb]
    push_cast
    exact full_score_near (Nat.cast_nonneg a) (Nat.cast_nonneg j) hjR heq
  · intro T _ hT
    push_cast
    exact hd.trans_le (two_lower c hj.le h0 T hT)

end CS
