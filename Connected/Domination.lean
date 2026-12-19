module

public import Connected.Deletion

@[expose] public section

/-!
# Degree domination by complete multipartite graphs

In the recursive step the neighbors of a vertex of maximum degree use
one fewer color. All remaining vertices form a new class. The argument
allows empty classes and does not require the original graph to be connected.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Erdős's degree domination lemma for graphs with no clique of size `r + 1`. -/
theorem dominate [Fintype V] {r : ℕ} (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    ∃ c : V → Fin r, ∀ v, G.degree v ≤ (multi c).degree v := by
  classical
  obtain ⟨c, _, hd⟩ := joint_partition G hr hG
  exact ⟨c,hd⟩

end CS
