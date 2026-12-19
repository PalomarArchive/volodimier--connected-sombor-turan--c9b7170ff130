module

public import Connected.Gap
public import Connected.Whole
public import Connected.Shifted

@[expose] public section

/-!
# A sharper deficit estimate for two parts

For pairs we use the constant weight on the balanced graph. For larger sets
we scale the centre by the required fraction of the extremal score. This
retains the quadratic term in the tolerance and isolates the parity cost.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n k : ℕ}

private lemma two_ref_aux (B : SimpleGraph (Fin n)) [inst : DecidableRel B.Adj]
    (c : Fin n → Fin 2) (he : B = multi c) (hb : Balanced (part c)) (hn : 72 ≤ n) :
    Z B = (n:ℝ)*edges B ∧ edges B ≤ (n:ℝ)^2/4 ∧
      0 < Q B 2 ∧ (score B 2)^2 = edges B * Q B 2 := by
  subst B
  rw [show inst = instDecidableRelAdjMulti c from Subsingleton.elim _ _]
  clear inst
  have ht := parts_two c
  rw [Fintype.card_fin] at ht
  have hw : (part c 0 : ℝ) + part c 1 = n := by exact_mod_cast ht
  have hp : 0 < part c 0 := by have := hb 1 0; omega
  have hq : 0 < part c 1 := by have := hb 0 1; omega
  have hs : Q (multi c) 2 = edges (multi c) *
      (Real.sqrt ((part c 0:ℝ)^2 + (part c 1:ℝ)^2))^2 := by
    rw [← m_two, Q, m, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ ha => by rw [weight_multi_two c ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [whole_moment, Fintype.card_fin, edges_multi_two]
  · rw [edges_multi_two, ← hw]
    linarith only [sq_nonneg ((part c 0:ℝ) - part c 1)]
  · rw [hs, edges_multi_two]
    positivity
  · rw [hs, score_multi_two]
    ring

private lemma two_reference (hn : 72 ≤ n) :
    let B := turanGraph n 2
    Z B = (n:ℝ)*edges B ∧ edges B ≤ (n:ℝ)^2/4 ∧
      0 < Q B 2 ∧ (score B 2)^2 = edges B * Q B 2 :=
  two_ref_aux _ _ (turan_colors n 2 (by decide)).symm (colors_balanced _ _ _) hn

private lemma two_pair_deficit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hn : 72 ≤ n) (hf : G.CliqueFree 3) (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hnear : (1-ε)*score (turanGraph n 2) 2 ≤ score G 2) :
    edges (turanGraph n 2) - edges G ≤ ((2*ε-ε^2)/4)*(n:ℝ)^2 := by
  let B := turanGraph n 2
  obtain ⟨_,hb,hqpos,heq⟩ := two_reference hn
  have hQ : Q G 2 ≤ Q B 2 := by
    rw [Q_two, Q_two]
    have hed : edges G ≤ edges B := by
      unfold edges
      exact_mod_cast (show G.edgeFinset.card ≤ (turanGraph n 2).edgeFinset.card from
        by simpa only [Fintype.card_fin] using
          (show G.edgeFinset.card ≤ turanNumber (Fintype.card (Fin n)) 2
            from (show G.CliqueFree (2 + 1) from hf).card_edgeFinset_le))
    have hg := degree_cube_gap G (by decide : 0 < 2) hf
    unfold B at *
    linarith only [hg, hed]
  have hcs : score G 2 ^ 2 ≤ edges G * Q G 2 := by
    have hh := sum_mul_sq_le_sq_mul_sq (sets G 2) (fun _ => (1:ℝ)) (weight G)
    rw [← m_two]
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, score, m, Q] using hh
  have he' : (1-ε)^2 * edges B ≤ edges G := by
    apply le_of_mul_le_mul_right _ hqpos
    rw [mul_assoc, ← heq, ← mul_pow]
    have hpos : 0 ≤ (1-ε)*score B 2 := by
      apply mul_nonneg (by linarith)
      exact sum_nonneg fun _ _ => Real.sqrt_nonneg _
    exact (pow_le_pow_left₀ hpos hnear 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hQ (by unfold edges; positivity)))
  have he2 : 0 ≤ 2*ε-ε^2 := by nlinarith
  linarith only [he', mul_le_mul_of_nonneg_left hb he2]

private lemma two_Q_bound (hn : 72 ≤ n) (hk : 3 ≤ k) :
    Q (turanGraph n 2) k ≤ (k:ℝ) * N n k * ((n:ℝ)^2/4) := by
  let B := turanGraph n 2
  obtain ⟨hz,hb,_⟩ := two_reference hn
  have hcap := cap_le B (by omega : 2 ≤ k) (le_refl (0:ℝ))
  have hs : 0 ≤ ∑ v, b n k 0 (B.degree v) :=
    sum_nonneg fun _ _ => by unfold b; positivity
  simp only [Fintype.card_fin, mul_zero, zero_mul, add_zero] at hcap
  have hQ : Q B k ≤ N (n-1) (k-1) * Z B := hcap.trans (sub_le_self _ hs)
  rw [hz, ← mul_assoc, choose_mul (by omega : 3 ≤ n) hk] at hQ
  exact hQ.trans (mul_le_mul_of_nonneg_left hb (by unfold N; positivity))

/-- The balanced degrees have radius exactly zero on even orders, and
at most half a unit on odd orders. -/
private lemma two_residual (hn : 72 ≤ n) (k : ℕ) :
    let B := turanGraph n 2
    ∑ a ∈ sets B k, (weight B a - Real.sqrt k * ((n:ℝ)/2))^2 ≤
      (k:ℝ) * N n k * (((n%2:ℕ):ℝ)/4) := by
  intro B
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  let z := (n:ℝ)/2
  let r := ((n%2:ℕ):ℝ)/2
  have hr : r ≤ z := by
    unfold r z
    gcongr; omega
  have hrsq : r^2 = ((n%2:ℕ):ℝ)/4 := by
    have hc : n%2 = 0 ∨ n%2 = 1 := by omega
    unfold r
    rcases hc with h|h <;> rw [h] <;> norm_num
  have hd (v : Fin n) : z-r ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ z+r := by
    have h := edge_z_two v
    have hu : n ≤ 2*B.degree v+1 ∧ 2*B.degree v ≤ n+1 := by
      exact_mod_cast (show (n:ℝ) ≤ 2*(B.degree v:ℝ)+1 ∧
        2*(B.degree v:ℝ) ≤ n+1 from ⟨by linarith [h.1], by linarith [h.2]⟩)
    have h' : (n:ℝ) ≤ 2*(B.degree v:ℝ)+(n%2:ℕ) ∧ 2*(B.degree v:ℝ) ≤ n+(n%2:ℕ) := by
      exact_mod_cast (show n ≤ 2*B.degree v+(n%2) ∧ 2*B.degree v ≤ n+(n%2) by omega)
    unfold z r
    constructor <;> linarith only [h'.1, h'.2]
  have dev (a : Finset (Fin n)) (ha : a ∈ sets B k) :
      (weight B a - Real.sqrt k * z)^2 ≤ (k:ℝ)*r^2 := by
    have hl : Real.sqrt k * (z-r) ≤ weight B a := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hk]
      have h0 := sub_nonneg.mpr hr
      calc
        _ = ∑ _ ∈ a, (z-r)^2 := by
          rw [sum_const, ((mem_sets_iff B).mp ha).1, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun v _ => by gcongr; exact (hd v).1
    have hu := upper_weight B a ha (z+r) (by unfold z r; positivity) fun v => (hd v).2
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
      congrArg (fun x : ℝ => x * r^2) (Real.sq_sqrt hk)]
  have hs := sum_le_card_nsmul (sets B k)
    (fun a => (weight B a - Real.sqrt k*z)^2) ((k:ℝ)*r^2) dev
  rw [nsmul_eq_mul] at hs
  have hm := m_le B k
  rw [Fintype.card_fin] at hm
  refine hs.trans ((mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (k:ℝ)*r^2)).trans ?_)
  rw [hrsq]
  exact le_of_eq (by ring)

/-- Rescale the weight centre on the competitor so the relative loss
appears as one minus the squared score ratio. -/
private lemma two_scale (G B : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel B.Adj] {ε : ℝ} (hes : ε ≤ 1/10000)
    (hnear : (1-ε)*score B k ≤ score G k) :
    let z := (n:ℝ)/2
    let L := (1-ε)^2*z^2
    Q B k + (k:ℝ)*L*m B k - (Q G k + (k:ℝ)*L*m G k) ≤
      (2*ε-ε^2)*Q B k + (1-ε)^2 * ∑ a ∈ sets B k, (weight B a - Real.sqrt k*z)^2 := by
  intro z L
  let s := Real.sqrt k * z
  have hs : 0 ≤ s := by unfold s z; positivity
  have hstep : 2*((1-ε)*s) * ((1-ε)*score B k) ≤
      Q G k + m G k * ((1-ε)*s)^2 := by
    refine (mul_le_mul_of_nonneg_left hnear
      (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hs))).trans ?_
    rw [centred_identity G]
    exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hc := centred_identity B k s
  rw [show 2*((1-ε)*s) * ((1-ε)*score B k) =
        (1-ε)^2 * (2*s*score B k) by ring, hc] at hstep
  have hs2 : s^2 = (k:ℝ)*z^2 := by
    rw [show s = Real.sqrt k * z from rfl, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [mul_pow (1-ε) s, hs2] at hstep
  unfold L
  linarith only [hstep]

/-- At fixed order the entire score loss controls the deficit. The parity
correction vanishes for even order and costs at most 1/4 for odd order. -/
theorem two_deficit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ε : ℝ}
    (hn : 72 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (hf : G.CliqueFree 3)
    (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hnear : (1-ε)*score (turanGraph n 2) k ≤ score G k) :
    edges (turanGraph n 2) - edges G ≤ ((2*ε-ε^2)/4)*(n:ℝ)^2 + ((n%2:ℕ):ℝ)/4 := by
  rcases hk.eq_or_lt with h|hk'
  · subst k
    exact (two_pair_deficit G hn hf he hes hnear).trans (le_add_of_nonneg_right (by positivity))
  let B := turanGraph n 2
  let L := (1-ε)^2 * ((n:ℝ)/2)^2
  have hL : (4999/20000:ℝ)*(n:ℝ)^2 ≤ L := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hes (sq_nonneg (n:ℝ)),
      mul_nonneg (sq_nonneg ε) (sq_nonneg (n:ℝ))]
  have hZ := Z_gap G (by decide : 0 < 2) hf n (.inl le_rfl)
  have hA : 0 ≤ N (n-1) (k-1) := by unfold N; positivity
  have hphi := (mul_le_mul_of_nonneg_left hZ hA).trans
    (shifted_phi G (by decide : 0 < 2) hk' hf L hL)
  rw [← mul_assoc, choose_mul (by omega : 3 ≤ n) hk'] at hphi
  have hpos : 0 < (k:ℝ) * N n k := by
    have := Nat.choose_pos hkn
    have : 0 < k := by omega
    unfold N
    positivity
  have hquadratic : 0 ≤ 2*ε-ε^2 := by nlinarith
  apply le_of_mul_le_mul_left _ hpos
  refine (hphi.trans (two_scale G B hes hnear)).trans ?_
  have hα : (1-ε)^2 ≤ 1 := by linarith only [hquadratic]
  have h1 := mul_le_mul_of_nonneg_left (two_Q_bound hn hk') hquadratic
  have h2 := mul_le_mul_of_nonneg_left (two_residual hn k) (sq_nonneg (1-ε))
  have h3 := mul_le_mul_of_nonneg_right hα
    (by positivity : 0 ≤ (k:ℝ) * N n k * (((n%2:ℕ):ℝ)/4))
  linarith only [h1,h2,h3]

end CS
