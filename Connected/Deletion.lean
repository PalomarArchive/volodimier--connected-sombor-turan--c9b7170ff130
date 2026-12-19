module

public import Connected.Model

@[expose] public section

/-!
# The cost of making a clique-free graph multipartite

Füredi's deletion estimate follows by keeping track of internal edges in
the maximum-degree recursion. All edge counts in the recursion are directed.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of ordered adjacent pairs in a rectangle of vertices. -/
private def rect (s t : Finset V) : ℕ := ∑ x ∈ s, (t.filter (G.Adj x)).card

private theorem rect_flip (s t : Finset V) : rect G s t = rect G t s := by
  simp only [rect, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private theorem rect_split (s t : Finset V) (p : V → Prop) [DecidablePred p] :
    rect G s t = rect G (s.filter p) t + rect G (s.filter fun x => ¬ p x) t :=
  (sum_filter_add_sum_filter_not s p (fun x => (t.filter (G.Adj x)).card)).symm

private theorem rect_blocks (s : Finset V) (p : V → Prop) [DecidablePred p] :
    let U := s.filter p
    let W := s.filter fun x => ¬ p x
    rect G s s = rect G U U + 2 * rect G W U + rect G W W := by
  dsimp only
  rw [rect_split G s s p, rect_flip G _ s, rect_flip G _ s,
      rect_split G s (s.filter p) p, rect_split G s (s.filter fun x => ¬ p x) p,
      rect_flip G (s.filter p) (s.filter fun x => ¬ p x)]
  omega

private theorem rect_congr (H : SimpleGraph V) [DecidableRel H.Adj] {s t : Finset V}
    (h : ∀ x ∈ s, ∀ y ∈ t, G.Adj x y ↔ H.Adj x y) :
    rect G s t = rect H s t :=
  sum_congr rfl fun x hx => congrArg card (filter_congr (h x hx))

private theorem rect_zero {s t : Finset V} (h : ∀ x ∈ s, ∀ y ∈ t, ¬ G.Adj x y) :
    rect G s t = 0 := by
  apply sum_eq_zero
  intro x hx
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy => h x hx y hy)

private theorem rect_full {s t : Finset V} (h : ∀ x ∈ s, ∀ y ∈ t, G.Adj x y) :
    rect G s t = s.card * t.card := by
  exact sum_const_nat fun x hx => congrArg card (filter_eq_self.mpr (h x hx))

/-- The non-neighbours of a maximum-degree vertex form the next part W.
Edges within W count twice against its total degree budget. -/
private theorem deletion_on (k : ℕ) (s : Finset V) (hs : G.CliqueFreeOn s (k + 1 + 1)) :
    ∃ c : V → Fin (k + 1), rect G s s + rect (G \ multi c) s s ≤ rect (multi c) s s ∧
      ∀ v ∈ s, (s.filter (G.Adj v)).card ≤ (s.filter (fun w => c v ≠ c w)).card := by
  induction k generalizing s with
  | zero =>
    have hh : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y :=
      fun x hx y hy h => (G.cliqueFreeOn_two.mp hs) hx hy h.ne h
    refine ⟨fun _ => 0, ?_, fun v hv => card_le_card ?_⟩
    case refine_2 =>
      intro w hw
      obtain ⟨hw, hvw⟩ := mem_filter.mp hw
      exact False.elim (hh v hv w hw hvw)
    rw [rect_zero G hh, rect_zero (G \ _) (s := s) (t := s)
      (fun x hx y hy h => hh x hx y hy (h.1))]
    exact Nat.zero_le _
  | succ k ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun v => (s.filter (G.Adj v)).card) h
      let U := s.filter (G.Adj x)
      let W := s.filter fun y => ¬ G.Adj x y
      have hu : G.CliqueFreeOn U (k + 1 + 1) :=
        (hs.of_succ G hx).subset G (fun _ hw => mem_filter.mp hw)
      obtain ⟨c, hc, hdeg⟩ := ih U hu
      let d : V → Fin (k + 1 + 1) := fun v => if G.Adj x v then (c v).succ else 0
      have hdom : ∀ v ∈ s, (s.filter (G.Adj v)).card ≤ (s.filter (fun w => d v ≠ d w)).card := by
        intro v hv
        by_cases hxv : G.Adj x v
        · -- Inside U, use the inductive bound. Outside U, every vertex is now a neighbor.
          rw [← card_filter_add_card_filter_not (s := s.filter (G.Adj v)) (G.Adj x),
            ← card_filter_add_card_filter_not (s := s.filter (fun w => d v ≠ d w)) (G.Adj x)]
          apply Nat.add_le_add
          · rw [filter_comm (G.Adj v) (G.Adj x), filter_comm (fun w => d v ≠ d w) (G.Adj x)]
            refine le_trans (hdeg v (mem_filter.mpr ⟨hv, hxv⟩)) (card_le_card ?_)
            intro w hw
            obtain ⟨hw, hne⟩ := mem_filter.mp hw
            have hxw := (mem_filter.mp hw).2
            exact mem_filter.mpr ⟨hw, by simpa [d, hxv, hxw] using hne⟩
          · apply card_le_card
            intro w hw
            obtain ⟨hw, hxw⟩ := mem_filter.mp hw
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hw).1,
              by simp [d, hxv, hxw]⟩, hxw⟩
        · -- Outside U, the new degree is at least the old maximum.
          refine le_trans (hmax v hv) (card_le_card ?_)
          intro w hw
          obtain ⟨hw, hxw⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨hw, by simp [d, hxv, hxw, Ne.symm (Fin.succ_ne_zero (c w))]⟩
      refine ⟨d, ?_, hdom⟩
      have lift : ∀ v ∈ U, d v = (c v).succ :=
        fun _ hv => ite_eq_left (mem_filter.mp hv).2
      have zero : ∀ v ∈ W, d v = 0 :=
        fun _ hv => ite_eq_right (mem_filter.mp hv).2
      have same : ∀ v ∈ U, ∀ w ∈ U, (multi d).Adj v w ↔ (multi c).Adj v w := by
        intro v hv w hw
        simp [multi, lift v hv, lift w hw]
      have cross : ∀ v ∈ W, ∀ w ∈ U, (multi d).Adj v w :=
        fun v hv w hw => show d v ≠ d w by rw [zero v hv, lift w hw]; exact Ne.symm (Fin.succ_ne_zero _)
      have outside : ∀ v ∈ W, ∀ w ∈ W, ¬ (multi d).Adj v w :=
        fun v hv w hw h => h ((zero v hv).trans (zero w hw).symm)
      have hcap : rect G W U + rect G W W ≤ W.card * U.card := by
        rw [rect_flip G W U, ← rect_split G s W (G.Adj x), rect_flip]
        calc
          _ ≤ ∑ _v ∈ W, U.card := sum_le_sum fun v hv => hmax v (mem_filter.mp hv).1
          _ = _ := sum_const_nat fun _ _ => rfl
      rw [rect_blocks G s (G.Adj x), rect_blocks (G \ multi d) s (G.Adj x),
        rect_blocks (multi d) s (G.Adj x), rect_congr (multi d) (multi c) same,
        rect_full _ cross, rect_zero _ outside,
        rect_congr (G \ multi d) (G \ multi c) (s := U) (t := U)
          (fun v hv w hw => by simp only [sdiff_adj, same v hv w hw]),
        rect_zero (G \ multi d) (s := W) (t := U) (fun v hv w hw h => h.2 (cross v hv w hw)),
        rect_congr (G \ multi d) G (s := W) (t := W)
          (fun v hv w hw => by simp only [sdiff_adj, outside v hv w hw, not_false_eq_true, and_true])]
      dsimp only [U, W] at hc hcap ⊢
      omega
    · refine ⟨fun _ => 0, ?_⟩
      simp [rect, not_nonempty_iff_eq_empty.mp h]

variable [Fintype V]

private theorem rect_univ : rect G univ univ = 2 * G.edgeFinset.card := by
  simpa only [degree, neighborFinset_eq_filter, rect] using G.sum_degrees_eq_twice_card_edges

/-- Deleting all edges lying inside the chosen parts costs no more than
the edge deficit relative to the complete graph on those parts. -/
theorem joint_partition [DecidableEq V] {r : ℕ} (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    ∃ c : V → Fin r, internal G c ≤ edges (multi c) - edges G ∧
      ∀ v, G.degree v ≤ (multi c).degree v := by
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨c, hc, hd⟩ := deletion_on G k univ hG.cliqueFreeOn
    have hdom (v : V) : G.degree v ≤ (multi c).degree v := by
      rw [degree, degree, G.neighborFinset_eq_filter, (multi c).neighborFinset_eq_filter]
      exact hd v (mem_univ v)
    refine ⟨c, ?_, hdom⟩
    have hs : rect (G \ multi c) univ univ = 2 * #(G.edgeFinset \ (multi c).edgeFinset) := by
      rw [rect_univ (G \ multi c)]
      congr 2
      ext e
      simp only [mem_edgeFinset, edgeSet_sdiff, Finset.mem_sdiff, Set.mem_sdiff]
    rw [rect_univ G, hs, rect_univ (multi c)] at hc
    unfold internal edges
    rw [le_sub_iff_add_le]
    norm_cast
    omega

theorem deletion [DecidableEq V] {r : ℕ} (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    ∃ c : V → Fin r, internal G c ≤ edges (multi c) - edges G := by
  obtain ⟨c, hc, _⟩ := joint_partition G hr hG
  exact ⟨c, hc⟩

end CS
