module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Contrapose
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

@[expose] public section

noncomputable section
namespace CS
open Finset SimpleGraph

def Balanced {r : ℕ} (a : Fin r → ℕ) : Prop := ∀ i j, a i ≤ a j + 1

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
def part (c : V → Fin r) (i : Fin r) : ℕ := (univ.filter (fun v => c v = i)).card
def multi (c : V → Fin r) : SimpleGraph V where
  Adj v w := c v ≠ c w
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩
instance (c : V → Fin r) : DecidableRel (multi c).Adj :=
  fun v w => inferInstanceAs (Decidable (c v ≠ c w))
def colors (n r : ℕ) (hr : 0 < r) : Fin n → Fin r := fun v => ⟨v.val % r, Nat.mod_lt _ hr⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def sets (k : ℕ) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard k).filter (fun s => (G.induce (s : Set V)).Connected)
def weight (s : Finset V) : ℝ := Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)
def score (k : ℕ) : ℝ := ∑ s ∈ sets G k, weight G s
def m (k : ℕ) : ℝ := ((sets G k).card : ℝ)
def Q (k : ℕ) : ℝ := ∑ s ∈ sets G k, (weight G s)^2
def Z : ℝ := ∑ v, (G.degree v : ℝ)^2
def edges : ℝ := (G.edgeFinset.card : ℝ)
def N (n k : ℕ) : ℝ := (n.choose k : ℝ)
def b (n k : ℕ) (L : ℝ) (d : ℕ) : ℝ :=
  ((d : ℝ)^2 + L) * ((n - 1 - d).choose (k-1) : ℝ)
def internal (c : V → Fin r) : ℝ := ((G.edgeFinset \ (multi c).edgeFinset).card : ℝ)
end CS
