module

public import Connected.TwoScore
public import Connected.TwoEdits
public import Connected.ManyScore
public import Connected.ManyMoments
public import Connected.Stability

@[expose] public section

/-!
# Sharp uniform edit stability at each small tolerance

In two parts we keep the integer cost of balancing, including the odd-order
correction. With more parts we bound the cost due to unequal sizes separately
from the part of the deficit due to missing edges.
-/
noncomputable section
namespace CS
open Finset SimpleGraph

private lemma radius_bounds (ε : ℝ) (he : 0 ≤ ε) (hes : ε ≤ 1/10000) :
    let R := Real.sqrt (2*ε-ε^2)/2
    R^2 = (2*ε-ε^2)/4 ∧ 0 ≤ R ∧ R ≤ 1/8 ∧
      6*ε + 64/100 * Real.sqrt ε ≤ R*(1-R) := by
  intro R
  have ha : 0 ≤ 2*ε-ε^2 := by nlinarith
  have hr : R^2 = (2*ε-ε^2)/4 := by
    unfold R
    rw [div_pow, Real.sq_sqrt ha]
    ring
  have hp : 0 ≤ R := by unfold R; positivity
  have hu : Real.sqrt ε ≤ 1/100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hs : ε ≤ Real.sqrt ε / 100 := by
    nlinarith only [Real.sq_sqrt he, mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg ε)]
  have hlow : 707/1000 * Real.sqrt ε ≤ R := by
    apply le_of_sq_le_sq _ hp
    rw [mul_pow, Real.sq_sqrt he, hr]
    nlinarith
  exact ⟨hr, hp, by nlinarith, by nlinarith⟩

private lemma two_cost {x j n t b : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n/8)
    (hj : 0 ≤ j) (hji : j = 0 ∨ 1 ≤ j) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 1 ≤ t) (hd : j^2+b*j ≤ t) (hs : t ≤ x^2+b/4) :
    3*(t-(j^2+b*j)) + j*(n-j) ≤ x*(n-x) := by
  rcases hji with h|h
  · subst j
    nlinarith only [ht,hs,hb',mul_le_mul_of_nonneg_right hxn hx]
  have hbj := mul_le_mul_of_nonneg_left h hb
  have hjx : j ≤ x := le_of_sq_le_sq (by linarith) hx
  have hdiff : 0 ≤ (x-j)*(n-4*(x+j)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith only [hdiff,hs,hbj,hb]

private lemma many_factor (r : ℝ) (hr : 3 ≤ r) :
    2*(2/(155/100))*(1-1/r+1/60)^2 ≤ (64/100)^2*r := by
  have hpos : 0 < r := by linarith
  field_simp
  have h : 0 ≤ r-3 := by linarith
  linarith only [h, sq_nonneg (r-3), pow_nonneg h 3]

private lemma many_cost {r n ε δ t : ℝ} (hr : 3 ≤ r) (hn : 0 ≤ n)
    (he : 0 ≤ ε) (ht : t ≤ 2*ε*n^2)
    (hd : δ ≤ (2/(155/100))*(1-1/r+1/60)^2*ε*n^2) :
    3*t+n*Real.sqrt (2*δ/r) ≤ (6*ε+64/100*Real.sqrt ε)*n^2 := by
  have h : Real.sqrt (2*δ/r) ≤ (64/100)*Real.sqrt ε*n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt he, div_le_iff₀ (by linarith : 0 < r)]
    linarith only [hd,mul_le_mul_of_nonneg_right (many_factor r hr)
      (by positivity : 0 ≤ ε*n^2)]
  linarith only [ht, mul_le_mul_of_nonneg_left h hn]

private lemma nat_edges_gap {n : ℕ} (X Y : SimpleGraph (Fin n))
    [DecidableRel X.Adj] [DecidableRel Y.Adj] (h : 0 < edges X - edges Y) :
    1 ≤ edges X - edges Y := by
  rw [sub_pos, edges, edges, Nat.cast_lt] at h
  rw [le_sub_iff_add_le, add_comm, edges, edges]
  exact_mod_cast Nat.succ_le_of_lt h

/-- All sizes, clique limits and set sizes satisfy the same sharp profile. -/
theorem profile_upper {n r k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hf : G.CliqueFree (r+1)) (he : 0 ≤ ε) (hes : ε ≤ 1/10000)
    (hnear : (1-ε)*score (turanGraph n r) k ≤ score G k) :
    ∃ T : SimpleGraph (Fin n), ∃ _ : DecidableRel T.Adj,
      Nonempty (T ≃g turanGraph n r) ∧ editDist G T ≤
        (Real.sqrt (2*ε-ε^2)/2)*(1-Real.sqrt (2*ε-ε^2)/2)*(n:ℝ)^2 := by
  obtain ⟨hsq,hR,hR8,hprof⟩ := radius_bounds ε he hes
  have hr0 : 0 < r := by omega
  by_cases hi : Nonempty (G ≃g turanGraph n r)
  · refine ⟨G, inferInstance, hi, ?_⟩
    simp [editDist]
    apply mul_nonneg _ (sq_nonneg _)
    exact mul_nonneg hR (by linarith)
  have ht := edge_deficit_pos G hr0 hf
  rw [Fintype.card_fin] at ht
  have ht1 := nat_edges_gap _ _ (ht hi)
  have hu := (stability_of_gap G hn hr hrn hk hkn hf he hnear
    (labelled_gap hn hr hrn hk G hf)).1
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h72 : 72 ≤ n := by
    by_contra! h
    have hu' : (n:ℝ) ≤ 71 := by exact_mod_cast (show n ≤ 71 by omega)
    have hsq' : ((n:ℝ)-1)^2 ≤ 70^2 := by nlinarith
    have h := mul_le_mul (by linarith : 2*ε ≤ 2/10000) hsq' (sq_nonneg _) (by norm_num)
    linarith only [hu,ht1,h]
  obtain ⟨c,hc,hdom⟩ := joint_partition G hr0 hf
  have hpart : edges G ≤ edges (multi c) :=
    sub_nonneg.mp ((show 0 ≤ internal G c by unfold internal; positivity).trans hc)
  rcases hr.eq_or_lt with h | h
  · subst r
    obtain ⟨j,T,inst,hiso,hδ,hcost⟩ := two_upper G c hc
    refine ⟨T,inst,hiso,hcost.trans ?_⟩
    have hdef := two_deficit G h72 hk hkn hf he hes hnear
    rw [← hsq] at hdef
    have ht' := two_cost (n := (n:ℝ))
      (mul_nonneg hR (Nat.cast_nonneg n))
      (by linarith only [mul_le_mul_of_nonneg_right hR8 (Nat.cast_nonneg n)])
      (Nat.cast_nonneg j) (by exact_mod_cast (show j = 0 ∨ 1 ≤ j by omega))
      (Nat.cast_nonneg (n%2)) (by exact_mod_cast (show n%2 ≤ 1 by omega))
      ht1 (by linarith only [hδ,hpart]) (by rw [mul_pow]; exact hdef)
    linarith only [ht',hδ]
  · have hr3 : 3 ≤ r := h
    have hnt : edges (turanGraph n r)-edges G ≤ 2*ε*(n:ℝ)^2 :=
      hu.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hdt : edges (turanGraph n r)-edges (multi c) ≤ edges (turanGraph n r)-edges G :=
      sub_le_sub_left hpart _
    have hsmall : edges (turanGraph n r)-edges (multi c) ≤ (n:ℝ)^2/5000 := by
      linarith only [hdt,hnt,mul_le_mul_of_nonneg_right hes (sq_nonneg (n:ℝ))]
    have hδ : edges (turanGraph n r)-edges (multi c) ≤
        (2/(155/100):ℝ)*(1-1/(r:ℝ)+1/60)^2 * ε * (n:ℝ)^2 := by
      rcases le_or_gt (edges (turanGraph n r)-edges (multi c)) 0 with hz|hz
      · exact hz.trans (by positivity)
      obtain ⟨hZ,hQ⟩ := many_moments G c h72 hr3 hrn hdom hsmall
      exact many_score G h72 hr3 hrn hk hkn hf he hnear (nat_edges_gap _ _ hz) hdt hZ hQ
    obtain ⟨d,hb,hcost⟩ := edits_partition G hr0 c hc
    obtain ⟨T,inst,hiso,hdist⟩ := edit_witness G hr0 d hb
    refine ⟨T,inst,hiso,?_⟩
    have hbound := many_cost (by exact_mod_cast hr3 : (3:ℝ) ≤ r)
      (Nat.cast_nonneg n) he hnt hδ
    have hge : edges (multi c) ≤ edges (turanGraph n r) := by
      obtain ⟨b,_,henergy⟩ := balance_energy c hr0
      have hsum := sum_nonneg (s := univ) (fun i _ => sq_nonneg ((part c i : ℝ) - part b i))
      linarith only [hsum,henergy]
    linarith only [hdist,hbound,hcost,hge, mul_le_mul_of_nonneg_right hprof (sq_nonneg (n:ℝ))]

end CS
