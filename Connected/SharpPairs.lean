module

public import Connected.Model
public import Connected.Counts

@[expose] public section

/-!
# Connected pairs in a complete bipartite graph

Each eligible pair has one endpoint in each part, hence its full-graph
degree vector agrees with the two part sizes up to order.
-/
noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} [Fintype V]

private lemma pairSum {M : Type} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i, f i = f 0 + f 1 := by
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, sum_pair (by decide)]

theorem parts_two (c : V → Fin 2) : part c 0 + part c 1 = Fintype.card V := by
  rw [← pairSum (part c), sum_part]

theorem edges_multi_two (c : V → Fin 2) :
    edges (multi c) = (part c 0 : ℝ) * (part c 1 : ℝ) := by
  have hh : ∑ v, ((multi c).degree v : ℝ) = 2 * edges (multi c) := by
    unfold edges
    exact_mod_cast (multi c).sum_degrees_eq_twice_card_edges
  rw [multi_degree_sum, pairSum, ← parts_two c, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel] at hh
  linarith

variable [DecidableEq V]

theorem weight_multi_two (c : V → Fin 2) {s : Finset V} (hs : s ∈ sets (multi c) 2) :
    weight (multi c) s = Real.sqrt ((part c 0 : ℝ)^2 + (part c 1 : ℝ)^2) := by
  obtain ⟨u,v,huv,rfl⟩ := (mem_sets_two (multi c)).mp hs
  have hne := huv.ne
  change c u ≠ c v at huv
  rw [weight, sum_pair hne, multi_degree, multi_degree, ← parts_two c]
  generalize c u = i at huv ⊢
  generalize c v = j at huv ⊢
  fin_cases i <;> fin_cases j <;> simp [add_comm] at huv ⊢

theorem score_multi_two (c : V → Fin 2) :
    score (multi c) 2 = Real.sqrt ((part c 0 : ℝ)^2 + (part c 1 : ℝ)^2) * edges (multi c) := by
  unfold score
  rw [← m_two, m, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ hs => weight_multi_two c hs

end CS
