module

public import Connected.SharpPairs
public import Connected.Distances

@[expose] public section

/-!
# Large edit distances at small edge deficit

For two complete bipartite graphs, their symmetric difference is the
complete bipartite graph whose parts are the agreement and disagreement
sets of the two colourings. When the graphs have different numbers of
edges, both sets must be nonempty.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

private def signColour (a b : Fin 2) : Fin 2 := if a = b then 0 else 1

private lemma signColour_ne : ∀ a b d e : Fin 2,
    signColour a d ≠ signColour b e ↔
      (a ≠ b ∧ ¬d ≠ e) ∨ (d ≠ e ∧ ¬a ≠ b) := by decide

private lemma bipartite_edit_product {n : ℕ} (c d : Fin n → Fin 2) :
    let change := fun v => signColour (c v) (d v)
    editDist (multi c) (multi d) = (part change 0:ℝ) * part change 1 := by
  intro change
  rw [← edges_multi_two]
  have hs : (multi change).edgeFinset =
      ((multi c).edgeFinset \ (multi d).edgeFinset) ∪
      ((multi d).edgeFinset \ (multi c).edgeFinset) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      simp only [mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_union]
      exact signColour_ne (c v) (c w) (d v) (d w)
  have hd : Disjoint ((multi c).edgeFinset \ (multi d).edgeFinset)
      ((multi d).edgeFinset \ (multi c).edgeFinset) := by
    refine disjoint_left.mpr fun _ h h' => ?_
    exact (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [edges, editDist, hs, card_union_of_disjoint hd, Nat.cast_add]

private lemma edits_at_least_one {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (he : edges H - edges G = 1) :
    1 ≤ editDist G H := by
  rw [← he, sub_le_iff_le_add, editDist, edges, edges]
  norm_cast
  have hc := card_sdiff_add_card_inter H.edgeFinset G.edgeFinset
  have hi := card_le_card (inter_subset_right (s₁ := H.edgeFinset) (s₂ := G.edgeFinset))
  omega

/-- A complete bipartite graph one edge below the maximum requires
at least 2a-1 edits to become any balanced complete bipartite graph. -/
theorem edit_lower {a : ℕ} (c : Fin (2*a) → Fin 2)
    (he : edges (turanGraph (2*a) 2) - edges (multi c) = 1)
    (H : SimpleGraph (Fin (2*a))) [inst : DecidableRel H.Adj]
    (hH : Nonempty (H ≃g turanGraph (2*a) 2)) :
    (2:ℝ) * a - 1 ≤ editDist (multi c) H := by
  obtain ⟨e⟩ := hH
  have he' : edges H - edges (multi c) = 1 := by
    rw [edges, e.card_edgeFinset_eq]
    exact he
  clear he
  obtain ⟨d,hd⟩ : ∃ d : Fin (2*a) → Fin 2, H = multi d := by
    refine ⟨fun v => colors (2*a) 2 (by decide) (e v), ?_⟩
    ext v w
    rw [← e.map_adj_iff]
    simp only [multi, colors, ne_eq, turanGraph_adj, Fin.mk.injEq]
  subst H
  rw [show inst = instDecidableRelAdjMulti d from Subsingleton.elim _ _] at he' ⊢
  clear inst
  have hpos := edits_at_least_one _ _ he'
  let change := fun v => signColour (c v) (d v)
  have ht := parts_two change
  rw [Fintype.card_fin] at ht
  have ht' : (part change 0 : ℝ) + part change 1 = 2 * a := by exact_mod_cast ht
  have hm : editDist (multi c) (multi d) = (part change 0:ℝ) * part change 1 :=
    bipartite_edit_product c d
  rw [hm] at hpos ⊢
  have h0 : 1 ≤ part change 0 := by
    by_contra! h
    rw [show part change 0 = 0 by omega, Nat.cast_zero, zero_mul] at hpos
    norm_num at hpos
  have h1 : 1 ≤ part change 1 := by
    by_contra! h
    rw [show part change 1 = 0 by omega, Nat.cast_zero, mul_zero] at hpos
    norm_num at hpos
  have h0' : (1:ℝ) ≤ part change 0 := by exact_mod_cast h0
  have h1' : (1:ℝ) ≤ part change 1 := by exact_mod_cast h1
  nlinarith [mul_nonneg (sub_nonneg.mpr h0') (sub_nonneg.mpr h1')]

end CS
