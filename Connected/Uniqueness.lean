module

public import Connected.Iso

@[expose] public section

/-!
A positive lower bound proportional to the edge deficit implies uniqueness
by the equality case of Turán's theorem. The transfer to arbitrary finite
vertex types uses invariance under the canonical labelling by `Fin n`.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

/-- The gap estimate on graphs labelled by the initial segment of the naturals. -/
def FinLower (n r k : ℕ) (c : ℝ) : Prop :=
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.CliqueFree (r+1) →
    c * (edges (turanGraph n r) - edges H) ≤ score (turanGraph n r) k - score H k

theorem gap_constant_pos (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    0 < Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hk' : 0 < k := by omega
  have hd := sub_pos.mpr hn'
  have hc := Nat.choose_pos hkn
  unfold N
  positivity

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {r k : ℕ} {c : ℝ}

/-- The estimate does not depend on the choice of labels. -/
theorem lower_transfer (hf : G.CliqueFree (r+1)) (h : FinLower (Fintype.card V) r k c) :
    c * (edges (turanGraph (Fintype.card V) r) - edges G) ≤
      score (turanGraph (Fintype.card V) r) k - score G k := by
  classical
  let e := Iso.map (Fintype.equivFin V) G
  rw [score_iso e, edges_iso e]
  exact h _ (hf.comap e.symm.isContained)

/-- The edge deficit vanishes only at a graph isomorphic to the Turán graph. -/
theorem edge_deficit_pos (hr : 0 < r) (hf : G.CliqueFree (r+1))
    (hneq : ¬Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    0 < edges (turanGraph (Fintype.card V) r) - edges G := by
  rw [sub_pos, edges, edges, Nat.cast_lt]
  by_contra! h
  have hm : G.IsTuranMaximal r :=
    ⟨hf, fun _ _ ht => ht.card_edgeFinset_le.trans h⟩
  exact hneq ((isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp hm)

/-- Any positive per-edge lower bound singles out the Turán graph. -/
theorem unique_of_lower (hr : 0 < r) (hf : G.CliqueFree (r+1)) (hc : 0 < c)
    (h : FinLower (Fintype.card V) r k c) :
    score G k ≤ score (turanGraph (Fintype.card V) r) k ∧
      (score G k = score (turanGraph (Fintype.card V) r) k ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  by_cases hi : Nonempty (G ≃g turanGraph (Fintype.card V) r)
  · have eq := score_iso hi.some k
    exact ⟨eq.le, fun _ => hi, fun _ => eq⟩
  · have hlt := sub_pos.mp (lt_of_lt_of_le (mul_pos hc (edge_deficit_pos G hr hf hi))
      (lower_transfer G hf h))
    exact ⟨hlt.le, fun he => (hlt.ne he).elim, fun he => (hi he).elim⟩

end CS
