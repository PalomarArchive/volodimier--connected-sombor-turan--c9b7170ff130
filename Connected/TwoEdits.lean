module

public import Connected.EditsSharp

@[expose] public section

/-!
# Exact edit counts for bipartitions

Moving j vertices between the two parts reverses precisely the pairs with
one moved and one unmoved endpoint. On an even vertex set an imbalance of
j vertices forces at least j agreements and j disagreements with either
labelling of every balanced bipartition.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n : ℕ}

private lemma sign_count (c d : Fin n → Fin 2) (i : Fin 2) :
    part d i ≤ part c 0 + part (fun v => signColour (c v) (d v)) (signColour 1 i) := by
  unfold part
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro v hv
  obtain ⟨hu,hd⟩ := mem_filter.mp hv
  apply mem_union.mpr
  by_cases hv0 : c v = 0
  · exact Or.inl (mem_filter.mpr ⟨hu, hv0⟩)
  · have hv1 : c v = 1 := by omega
    exact Or.inr (mem_filter.mpr ⟨hu, by simp only [hv1,hd]⟩)

private lemma iso_colours {a : ℕ} (H : SimpleGraph (Fin (2*a)))
    (e : H ≃g turanGraph (2*a) 2) :
    ∃ d : Fin (2*a) → Fin 2, H = multi d ∧ part d 0 = a ∧ part d 1 = a := by
  let b := colors (2*a) 2 (by decide)
  let d := fun v => b (e v)
  have he (i : Fin 2) : part d i = part b i := by
    unfold part
    rw [card_filter, card_filter]
    exact Equiv.sum_comp e.toEquiv (fun x => if b x = i then 1 else 0)
  refine ⟨d, ?_, ?_⟩
  · ext v w
    rw [← e.map_adj_iff]
    simp only [multi, d, b, colors, ne_eq, turanGraph_adj, Fin.mk.injEq]
  · have ht := parts_two b
    rw [Fintype.card_fin] at ht
    have hb : Balanced (part b) := colors_balanced _ _ _
    have := hb 0 1
    have := hb 1 0
    rw [he, he]
    omega

/-- An unequal complete bipartite graph on 2a vertices with small class
of size a-j needs at least j(2a-j) edits to reach any balanced copy. -/
theorem two_lower {a j : ℕ} (c : Fin (2*a) → Fin 2) (hj : j ≤ a)
    (hc : part c 0 = a-j) (H : SimpleGraph (Fin (2*a))) [inst : DecidableRel H.Adj]
    (hH : Nonempty (H ≃g turanGraph (2*a) 2)) :
    (j:ℝ)*(2*(a:ℝ)-j) ≤ editDist (multi c) H := by
  obtain ⟨d,hd,h0,h1⟩ := iso_colours H hH.some
  subst H
  rw [show inst = instDecidableRelAdjMulti d from Subsingleton.elim _ _]
  clear inst
  let q := fun v => signColour (c v) (d v)
  have h₀ : part d 1 ≤ part c 0 + part q 0 := sign_count c d 1
  have h₁ : part d 0 ≤ part c 0 + part q 1 := sign_count c d 0
  have l₀ : (j:ℝ) ≤ part q 0 := by exact_mod_cast (show j ≤ part q 0 by omega)
  have l₁ : (j:ℝ) ≤ part q 1 := by exact_mod_cast (show j ≤ part q 1 by omega)
  have ht := parts_two q
  rw [Fintype.card_fin] at ht
  have ht' : (part q 0:ℝ) + part q 1 = 2 * a := by exact_mod_cast ht
  have hm : editDist (multi c) (multi d) = (part q 0:ℝ) * part q 1 :=
    bipartite_edit_product c d
  rw [hm, ← ht']
  nlinarith only [mul_nonneg (sub_nonneg.mpr l₀) (sub_nonneg.mpr l₁)]

private lemma subtriangle {V : Type} [DecidableEq V] (a b c : Finset V) :
    #(a \ c) ≤ #(a \ b) + #(b \ c) := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
  by_cases hb : x ∈ b
  · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hb,hc⟩))
  · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha,hb⟩))

private lemma edit_via (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c d : Fin n → Fin 2) (hc : internal G c ≤ edges (multi c) - edges G) :
    editDist G (multi d) ≤ 3*(edges (multi c) - edges G) + editDist (multi c) (multi d) := by
  let A := G.edgeFinset
  let B := (multi c).edgeFinset
  let D := (multi d).edgeFinset
  have ab := card_sdiff_add_card_inter A B
  have ba := card_sdiff_add_card_inter B A
  rw [inter_comm] at ba
  have hab : #(A \ B) + #A ≤ #B := by
    rw [le_sub_iff_add_le] at hc
    unfold internal edges at hc
    exact_mod_cast hc
  change (#(A \ D):ℝ) + #(D \ A) ≤ 3*((#B:ℝ)-#A) + ((#(B \ D):ℝ) + #(D \ B))
  rw [mul_sub, sub_add_eq_add_sub, le_sub_iff_add_le]
  norm_cast
  have := subtriangle A B D
  have := subtriangle D B A
  omega

private lemma parts_AB (c : Fin n → Fin 2) (i l : Fin 2) (hil : i ≠ l) :
    part c i + part c l = n ∧ edges (multi c) = (part c i:ℝ) * part c l := by
  have hc := parts_two c
  rw [Fintype.card_fin] at hc
  rw [edges_multi_two]
  have h : (i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 0) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hc,rfl⟩
  · rw [Nat.add_comm, mul_comm]
    exact ⟨hc,rfl⟩

private lemma turan_product (n : ℕ) :
    edges (turanGraph n 2) = ((n/2:ℕ):ℝ) * (((n/2:ℕ):ℝ) + (n%2:ℕ)) := by
  let c := colors n 2 (by decide)
  have he : edges (turanGraph n 2) = edges (multi c) := by
    congr 1
    exact (turan_colors _ _ _).symm
  have ht := parts_two c
  rw [Fintype.card_fin] at ht
  have hb : Balanced (part c) := colors_balanced _ _ _
  have := hb 0 1
  have := hb 1 0
  rw [he, edges_multi_two]
  rcases le_total (part c 0) (part c 1) with h|h
  · rw [show part c 0 = n/2 by omega, show part c 1 = n/2 + n%2 by omega, Nat.cast_add]
  · rw [show part c 1 = n/2 by omega, show part c 0 = n/2 + n%2 by omega, Nat.cast_add, mul_comm]

private lemma iso_of_product (d : Fin n → Fin 2)
    (he : edges (multi d) = edges (turanGraph n 2)) :
    Nonempty (multi d ≃g turanGraph n 2) := by
  have hcol : (multi d).Colorable 2 := ⟨Coloring.mk d (fun h => h)⟩
  have hcount : (multi d).edgeFinset.card = (turanGraph n 2).edgeFinset.card := by
    unfold edges at he
    exact_mod_cast he
  have hm : (multi d).IsTuranMaximal 2 :=
    ⟨hcol.cliqueFree (by decide), fun H _ hH =>
      ((isTuranMaximal_turanGraph (n := n) (by decide : 0 < 2)).2 hH).trans hcount.ge⟩
  have hh := hm.nonempty_iso_turanGraph
  rw [Fintype.card_fin] at hh
  exact hh

/-- Reassign a prescribed number of vertices from class l to class i. -/
private lemma two_switch (c : Fin n → Fin 2) (i l : Fin 2)
    (hil : i ≠ l) (j : ℕ) (hj : j ≤ part c l) :
    ∃ d : Fin n → Fin 2, part d i = part c i + j ∧
      editDist (multi c) (multi d) = (j:ℝ)*((n:ℝ)-j) := by
  obtain ⟨S,hS,hj'⟩ := Finset.exists_subset_card_eq
    (show j ≤ #(univ.filter fun v => c v = l) from hj)
  have hl (v) (hv : v ∈ S) : c v = l := (mem_filter.mp (hS hv)).2
  let d := fun v => if v ∈ S then i else c v
  refine ⟨d, ?_, ?_⟩
  · have hs : univ.filter (fun v => d v = i) = univ.filter (fun v => c v = i) ∪ S := by
      ext v
      by_cases hv : v ∈ S <;> simp [hv, d]
    have hdis : Disjoint (univ.filter (fun v => c v = i)) S := by
      refine disjoint_left.mpr fun v hvi hv => hil ?_
      exact (mem_filter.mp hvi).2.symm.trans (hl v hv)
    rw [part, hs, card_union_of_disjoint hdis, hj']
    rfl
  · let q := fun v => signColour (c v) (d v)
    have h1 : part q 1 = j := by
      have hs : univ.filter (fun v => q v = 1) = S := by
        ext v
        by_cases hv : v ∈ S
        · simp [hv, q, d, signColour, hl v hv, hil.symm]
        · simp [hv, q, d, signColour]
      rw [part, hs, hj']
    have ht := parts_two q
    rw [Fintype.card_fin, h1] at ht
    have hsum : (part q 0:ℝ) + j = n := by exact_mod_cast ht
    have hm : editDist (multi c) (multi d) = (part q 0:ℝ) * part q 1 :=
      bipartite_edit_product c d
    rw [hm, h1, mul_comm, eq_sub_of_add_eq hsum]

/-- Completing the given bipartition costs at most three times its edge
gain. Moving j vertices from the larger class then costs exactly j(n-j).
The missing-edge count of that complete bipartition retains the parity term. -/
theorem two_upper (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin 2) (hc : internal G c ≤ edges (multi c) - edges G) :
    ∃ (j : ℕ) (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      Nonempty (T ≃g turanGraph n 2) ∧
      edges (turanGraph n 2) - edges (multi c) = (j:ℝ)^2 + (n%2:ℕ)*(j:ℝ) ∧
      editDist G T ≤ 3*(edges (multi c)-edges G) + (j:ℝ)*((n:ℝ)-j) := by
  obtain ⟨i,l,hil,hle⟩ : ∃ i l : Fin 2, i ≠ l ∧ part c i ≤ part c l := by
    rcases le_total (part c 0) (part c 1) with h|h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨1,0,by decide,h⟩
  let j := n/2 - part c i
  obtain ⟨hs,he⟩ := parts_AB c i l hil
  have hj : j ≤ part c l := by omega
  obtain ⟨d,hd,hm⟩ := two_switch c i l hil j hj
  obtain ⟨ht,hed⟩ := parts_AB d i l hil
  refine ⟨j,multi d,inferInstance,iso_of_product d ?_,?_,?_⟩
  · rw [hed, turan_product, show part d i = n/2 by omega,
      show part d l = n/2 + n%2 by omega, Nat.cast_add]
  · have hi : (part c i:ℝ) = ((n/2:ℕ):ℝ) - j := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show part c i + j = n/2 by omega)
    rw [he, turan_product, hi, show part c l = n/2 + n%2 + j by omega,
      Nat.cast_add, Nat.cast_add]
    ring
  · rw [← hm]
    exact edit_via G c d hc

end CS
