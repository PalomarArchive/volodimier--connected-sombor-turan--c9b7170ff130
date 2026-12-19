module

public import Connected.Deletion
public import Connected.Balance

@[expose] public section

/-!
# Colourings as certificates for edge edits

The intersection with a complete multipartite graph is a colourable subgraph.
A balanced partition gives a copy of the Turán graph. In each case counts of
internal edges suffice to recover the number of edits.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

/-- Count the unordered pairs where the two graphs disagree. -/
def editDist {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : SimpleGraph V) [DecidableRel T.Adj] : ℝ :=
  ((G.edgeFinset \ T.edgeFinset).card : ℝ) + ((T.edgeFinset \ G.edgeFinset).card : ℝ)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {r : ℕ}

private theorem coloured (c : Fin n → Fin r) : (multi c).Colorable r :=
  ⟨Coloring.mk c (fun h => h)⟩

/-- There is an r-colourable subgraph on all vertices obtained by deleting
at most the edge deficit. -/
theorem delete_witness (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    ∃ H : SimpleGraph (Fin n), ∃ _inst : DecidableRel H.Adj,
      H ≤ G ∧ H.Colorable r ∧ edges G - edges H ≤ edges (turanGraph n r) - edges G := by
  obtain ⟨c, hc⟩ := deletion G hr hG
  refine ⟨G ⊓ multi c, inferInstance, inf_le_left, (coloured c).mono_left inf_le_right, ?_⟩
  have he : edges G - edges (G ⊓ multi c) = internal G c := by
    have eq : edges (G ⊓ multi c) = ((G.edgeFinset ∩ (multi c).edgeFinset).card : ℝ) := by
      unfold edges
      congr 2
      ext e
      simp only [mem_edgeFinset, edgeSet_inf, Finset.mem_inter, Set.mem_inter_iff]
    rw [eq, sub_eq_iff_eq_add]
    unfold edges internal
    exact_mod_cast (card_sdiff_add_card_inter G.edgeFinset (multi c).edgeFinset).symm
  have hmax : edges (multi c) ≤ edges (turanGraph n r) := by
    unfold edges
    exact_mod_cast (isTuranMaximal_turanGraph (n := n) hr).2
      ((coloured c).cliqueFree (Nat.lt_succ_self _))
  exact he.le.trans (hc.trans (sub_le_sub hmax le_rfl))

private theorem balanced_count (hr : 0 < r) (d : Fin n → Fin r) (hd : Balanced (part d)) :
    (multi d).edgeFinset.card = (turanGraph n r).edgeFinset.card := by
  let c := colors n r hr
  have eq : ∑ v, ((multi d).degree v : ℝ) = ∑ v, ((multi c).degree v : ℝ) := by
    rw [multi_degree_sum, multi_degree_sum]
    exact balanced_sums (part d) (part c) (sum_part d) (sum_part c) hd
      (colors_balanced n r hr) (fun a => (a : ℝ) * ((Fintype.card (Fin n) - a : ℕ) : ℝ))
  have eq' : ∑ v, (multi d).degree v = ∑ v, (multi c).degree v := by exact_mod_cast eq
  rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at eq'
  have hc : (multi d).edgeFinset.card = (multi c).edgeFinset.card := by omega
  have hh : (multi c).edgeFinset = (turanGraph n r).edgeFinset := by
    ext e
    simp only [mem_edgeFinset, c, turan_colors]
  exact hc.trans (congrArg card hh)

/-- For a fixed balanced colouring, each internal edge requires deleting
one edge and adding one more cross edge, on top of the original deficit. -/
theorem edit_witness (hr : 0 < r) (d : Fin n → Fin r) (hd : Balanced (part d)) :
    ∃ T : SimpleGraph (Fin n), ∃ _inst : DecidableRel T.Adj,
      Nonempty (T ≃g turanGraph n r) ∧ editDist G T =
        edges (turanGraph n r) - edges G + 2 * internal G d := by
  have he := balanced_count hr d hd
  have hm : (multi d).IsTuranMaximal r := by
    refine ⟨(coloured d).cliqueFree (Nat.lt_succ_self _), fun H _ hH => ?_⟩
    exact ((isTuranMaximal_turanGraph (n := n) hr).2 hH).trans he.ge
  refine ⟨multi d, inferInstance, ?_, ?_⟩
  · have hh := hm.nonempty_iso_turanGraph
    rw [Fintype.card_fin] at hh
    exact hh
  · have h₁ := card_sdiff_add_card_inter G.edgeFinset (multi d).edgeFinset
    have h₂ := card_sdiff_add_card_inter (multi d).edgeFinset G.edgeFinset
    rw [Finset.inter_comm, he] at h₂
    unfold editDist edges internal
    have h₃ := congrArg (Nat.cast : ℕ → ℝ) h₁
    have h₄ := congrArg (Nat.cast : ℕ → ℝ) h₂
    push_cast at h₃ h₄
    linarith

end CS
