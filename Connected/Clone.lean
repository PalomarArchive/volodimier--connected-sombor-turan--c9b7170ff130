module

public import Connected.Model

@[expose] public section

/-!
# Symmetrization for a quadratic degree objective

For a nonedge, clone each endpoint onto the other in two separate graphs.
Their edge counts sum to twice the original count. The sum of the two squared
degree totals increases strictly if a third vertex distinguishes the endpoints.
Thus every maximizer has transitive nonadjacency. The final coloring argument
allows empty classes.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At the new vertex, all old neighbours of the source are copied. -/
private theorem cloned_degree {s t : V} (hst : ¬ G.Adj s t) :
    (G.replaceVertex s t).degree t = G.degree s := by
  rw [degree, degree]
  congr 1
  ext w
  rw [mem_neighborFinset, mem_neighborFinset]
  by_cases hw : w = t
  · subst w
    simp [hst]
  · exact G.adj_replaceVertex_iff_of_ne_right s hw

/-- At any other vertex, only the indicator of adjacency to `t` can change. -/
private theorem other_degree {s t v : V} (hvt : v ≠ t) :
    (G.replaceVertex s t).degree v + (if G.Adj v t then 1 else 0) =
      G.degree v + (if G.Adj v s then 1 else 0) := by
  rw [degree, degree, neighborFinset_eq_filter, neighborFinset_eq_filter,
      card_filter, card_filter, ← add_sum_erase _ _ (mem_univ t),
      ← add_sum_erase univ (fun w => if G.Adj v w then 1 else 0) (mem_univ t)]
  have he : (∑ w ∈ univ.erase t, if (G.replaceVertex s t).Adj v w then 1 else 0 : ℕ) =
      ∑ w ∈ univ.erase t, if G.Adj v w then 1 else 0 := by
    refine sum_congr rfl fun w hw => ?_
    simp only [G.adj_replaceVertex_iff_of_ne s hvt (mem_erase.mp hw).1]
  rw [he]
  have hadj : (G.replaceVertex s t).Adj v t ↔ G.Adj v s := by
    rw [adj_comm, G.adj_replaceVertex_iff_of_ne_right s hvt, adj_comm]
  simp only [hadj]
  omega

private theorem source_degree {s t : V} (hst : ¬ G.Adj s t) (hne : s ≠ t) :
    (G.replaceVertex s t).degree s = G.degree s := by
  simpa [hst] using other_degree G (s := s) hne

private theorem clone_pair {s t v : V} (hst : ¬ G.Adj s t) (hne : s ≠ t) :
    (G.degree v : ℝ)^2 + (G.degree (Equiv.swap s t v) : ℝ)^2 ≤
      ((G.replaceVertex s t).degree v : ℝ)^2 + ((G.replaceVertex t s).degree v : ℝ)^2 := by
  have hts : ¬ G.Adj t s := fun h => hst h.symm
  by_cases hvs : v = s
  · subst v
    rw [Equiv.swap_apply_left, source_degree G hst hne, cloned_degree G hts]
  by_cases hvt : v = t
  · subst v
    rw [Equiv.swap_apply_right, source_degree G hts hne.symm, cloned_degree G hst, add_comm]
  rw [Equiv.swap_apply_of_ne_of_ne hvs hvt]
  have hsum : ((G.replaceVertex s t).degree v : ℝ) + ((G.replaceVertex t s).degree v : ℝ) =
      2 * G.degree v := by
    have H := other_degree G (s := s) hvt
    have J := other_degree G (s := t) hvs
    exact_mod_cast (show (G.replaceVertex s t).degree v + (G.replaceVertex t s).degree v =
      2 * G.degree v by omega)
  nlinarith only [sq_nonneg (((G.replaceVertex s t).degree v : ℝ) -
    (G.replaceVertex t s).degree v), congrArg (fun x : ℝ => x^2) hsum]

private theorem clone_strict {s t v : V} (hst : ¬ G.Adj s t) (hvs : G.Adj v s)
    (hvt : ¬ G.Adj v t) :
    (G.degree v : ℝ)^2 + (G.degree (Equiv.swap s t v) : ℝ)^2 <
      ((G.replaceVertex s t).degree v : ℝ)^2 + ((G.replaceVertex t s).degree v : ℝ)^2 := by
  have hne : v ≠ t := fun e => hst (e ▸ hvs.symm)
  rw [Equiv.swap_apply_of_ne_of_ne hvs.ne hne]
  have H := other_degree G (s := s) hne
  have J := other_degree G (s := t) hvs.ne
  simp only [hvs, hvt] at H J
  have H' : ((G.replaceVertex s t).degree v : ℝ) = G.degree v + 1 := by exact_mod_cast H
  have J' : ((G.replaceVertex t s).degree v : ℝ) + 1 = G.degree v := by exact_mod_cast J
  rw [H', ← J']
  linarith

private theorem clone_gain {s t v : V} (hst : ¬ G.Adj s t) (hvs : G.Adj v s)
    (hvt : ¬ G.Adj v t) :
    2 * Z G < Z (G.replaceVertex s t) + Z (G.replaceVertex t s) := by
  have hne : s ≠ t := fun e => hvt (e ▸ hvs)
  have he := Equiv.sum_comp (Equiv.swap s t) (fun i => (G.degree i : ℝ)^2)
  have h := sum_lt_sum (s := univ) (fun w _ => clone_pair G (v := w) hst hne)
    ⟨v, mem_univ _, clone_strict G hst hvs hvt⟩
  rw [sum_add_distrib, sum_add_distrib, he] at h
  rw [two_mul]
  exact h

private theorem clone_edges {s t : V} (hst : ¬ G.Adj s t) :
    edges (G.replaceVertex s t) + edges (G.replaceVertex t s) = 2 * edges G := by
  have hts : ¬ G.Adj t s := fun h => hst h.symm
  have hs := G.degree_le_card_edgeFinset s
  have ht := G.degree_le_card_edgeFinset t
  unfold edges
  rw [G.card_edgeFinset_replaceVertex_of_not_adj hst,
      G.card_edgeFinset_replaceVertex_of_not_adj hts]
  exact_mod_cast (show (#G.edgeFinset + G.degree s - G.degree t) +
    (#G.edgeFinset + G.degree t - G.degree s) = 2 * #G.edgeFinset by omega)

omit [Fintype V] [DecidableEq V] in
/-- Give one color to the non-neighbours of an arbitrary vertex, then recurse
on its neighbours. Transitivity makes every class independent and every two
distinct classes completely joined. -/
private theorem exact_color_on (ht : ∀ s t v, ¬ G.Adj s t → ¬ G.Adj v t → ¬ G.Adj v s)
    (k : ℕ) (u : Finset V) (hu : G.CliqueFreeOn u (k + 1 + 1)) :
    ∃ c : V → Fin (k + 1), ∀ v ∈ u, ∀ w ∈ u, G.Adj v w ↔ c v ≠ c w := by
  induction k generalizing u with
  | zero =>
    refine ⟨fun _ => 0, fun v hv w hw => ⟨fun hvw => ?_, fun h => (h rfl).elim⟩⟩
    exact False.elim (((G.cliqueFreeOn_two).mp hu) hv hw hvw.ne hvw)
  | succ k ih =>
    by_cases h : u.Nonempty
    · obtain ⟨x, hx⟩ := h
      let U := u.filter (G.Adj x)
      have hs : G.CliqueFreeOn U (k + 1 + 1) :=
        (hu.of_succ G hx).subset G (fun _ hw => mem_filter.mp hw)
      obtain ⟨c, hc⟩ := ih U hs
      let d : V → Fin (k + 1 + 1) := fun v => if G.Adj x v then (c v).succ else 0
      refine ⟨d, fun v hv w hw => ?_⟩
      by_cases hxv : G.Adj x v
      · by_cases hxw : G.Adj x w
        · simpa [d, hxv, hxw] using
            hc v (mem_filter.mpr ⟨hv, hxv⟩) w (mem_filter.mpr ⟨hw, hxw⟩)
        · have hvw : G.Adj v w := by
            by_contra hvw
            exact ht v w x hvw hxw hxv
          simp [d, hxv, hxw, hvw]
      · by_cases hxw : G.Adj x w
        · have hvw : G.Adj v w := by
            by_contra hvw
            exact ht w v x (fun a => hvw a.symm) hxv hxw
          simp [d, hxv, hxw, hvw, Ne.symm (Fin.succ_ne_zero (c w))]
        · have hvw : ¬G.Adj v w := ht w x v (fun a => hxw a.symm) (fun a => hxv a.symm)
          simp [d, hxv, hxw, hvw]
    · exact ⟨fun _ => 0, fun v hv => False.elim (h ⟨v,hv⟩)⟩

/-- The squared degree sum with any linear edge penalty is maximized at
a complete multipartite graph. A nonedge with distinct neighbourhoods would
allow two opposite clonings with strictly larger combined objective. -/
theorem clone_bound {n r : ℕ} (X : SimpleGraph (Fin n)) [DecidableRel X.Adj]
    (hr : 0 < r) (hG : X.CliqueFree (r+1)) (C : ℝ) :
    ∃ c : Fin n → Fin r, Z X - C * edges X ≤ Z (multi c) - C * edges (multi c) := by
  classical
  let f (H : SimpleGraph (Fin n)) := Z H - C * edges H
  have hf (H : SimpleGraph (Fin n)) [d : DecidableRel H.Adj] :
      f H = Z H - C * edges H := by
    unfold f
    rw [show (fun a b => Classical.propDecidable (H.Adj a b)) = d from Subsingleton.elim _ _]
  let S := (univ : Finset (SimpleGraph (Fin n))).filter (fun H => H.CliqueFree (r+1))
  have hX : X ∈ S := mem_filter.mpr ⟨mem_univ _, hG⟩
  obtain ⟨H, hH, hmax⟩ := S.exists_max_image f ⟨X,hX⟩
  have hc := (mem_filter.mp hH).2
  have ht : ∀ s t v, ¬ H.Adj s t → ¬ H.Adj v t → ¬ H.Adj v s := by
    intro s t v hst hvt hvs
    have h₁ := hmax (H.replaceVertex s t) (mem_filter.mpr ⟨mem_univ _, hc.replaceVertex s t⟩)
    have h₂ := hmax (H.replaceVertex t s) (mem_filter.mpr ⟨mem_univ _, hc.replaceVertex t s⟩)
    rw [hf, hf] at h₁ h₂
    have hz := clone_gain H hst hvs hvt
    have he := congrArg (fun x : ℝ => C * x) (clone_edges H hst)
    linarith only [h₁, h₂, hz, he]
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨c, hcol⟩ := exact_color_on H ht k univ hc.cliqueFreeOn
    have hm : H = multi c := by
      ext v w
      exact hcol v (mem_univ _) w (mem_univ _)
    refine ⟨c, ?_⟩
    rw [← hf X, ← hf (multi c), ← hm]
    exact hmax X hX

end CS
