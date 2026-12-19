module

public import Solution

/-!
Independent checks of the meaning of the formal statements. The triple
definition is the one used in the registered triplet project at revision
4e2a401f8184e5b5beb3772da118f5c361df3f7b.
-/

@[expose] public section
noncomputable section
namespace StatementCheck
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every connected unordered k-set occurs once. -/
theorem connected_sum (k : ℕ) :
    CS.score G k =
      ∑ s ∈ (univ.powersetCard k).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
        Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2) := rfl

/-- At k = 2, the sum is over the actual edge set. -/
theorem ordinary [DecidableEq V] :
    CS.score G 2 = ∑ e ∈ G.edgeFinset, Real.sqrt (∑ v ∈ e.toFinset, (G.degree v : ℝ)^2) := by
  have hp (x y : V) : s(x,y).toFinset = {x,y} := by ext; simp
  symm
  refine sum_bij (fun e _ => e.toFinset) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, G.mem_edgeSet] at he
      exact (CS.mem_sets_two G).mpr ⟨x,y,he,hp x y⟩
  · intro e _ f _ hef
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hef]
  · intro s hs
    obtain ⟨x,y,h,rfl⟩ := (CS.mem_sets_two G).mp hs
    exact ⟨s(x,y), mem_edgeFinset.mpr ((G.mem_edgeSet).mpr h), hp x y⟩

def triplet : ℝ :=
  ∑ s ∈ (univ.powersetCard 3).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2)

theorem same_triplet : CS.score G 3 = triplet G := rfl

theorem triple_coefficient (n : ℕ) (hn : 3 ≤ n) :
    Real.sqrt (3:ℕ) * CS.N n 3 / (2 * ((n:ℝ)-1)) =
      4 * (Real.sqrt 3 * n * ((n:ℝ)-2) / 48) := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega)] at h
  have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold CS.N
  push_cast
  apply (div_eq_iff (show 2 * ((n:ℝ)-1) ≠ 0 by linarith)).mpr
  linear_combination -(Real.sqrt 3 / 6) * h

/-- The factor 4 multiplies the earlier guarantee once per unit of edge deficit. -/
theorem stronger_triplet (r : ℕ) (hn : 3 ≤ Fintype.card V) (hr : 2 ≤ r)
    (hrn : r ≤ Fintype.card V) (hf : G.CliqueFree (r+1)) :
    let n := Fintype.card V
    4 * (Real.sqrt 3 * n * ((n:ℝ)-2) / 48) * (CS.edges (turanGraph n r) - CS.edges G) ≤
      triplet (turanGraph n r) - triplet G := by
  have h := CS.gap_bound G r 3 hn hr hrn (by decide) hn hf
  dsimp only at h
  rw [triple_coefficient _ hn, same_triplet, same_triplet] at h
  exact h

/-- The numerical example uses only the general theorem and exact arithmetic. -/
theorem hundred {k : ℕ} (X : SimpleGraph (Fin 100)) [DecidableRel X.Adj]
    (hk : 2 ≤ k) (hkn : k ≤ 100) (hX : X.CliqueFree 4)
    (hs : 9999/10000 * CS.score (turanGraph 100 3) k ≤ CS.score X k) :
    3332 ≤ X.edgeFinset.card ∧
    ∃ H : SimpleGraph (Fin 100), ∃ _inst : DecidableRel H.Adj,
      H ≤ X ∧ H.Colorable 3 ∧ X.edgeFinset.card ≤ H.edgeFinset.card + 1 := by
  obtain ⟨ht,⟨H,d,hle,hcol,hcost⟩,_⟩ :=
    CS.stability X (ε := 1/10000) (r := 3) (by decide) (by decide) (by decide)
      hk hkn hX (by norm_num) (by norm_num; norm_num at hs; exact hs)
  have he : CS.edges (turanGraph 100 3) = 3333 := by
    change (turanNumber 100 3 : ℝ) = 3333
    rw [turanNumber_three]
    norm_num
  have h₁ : (3331:ℝ) < CS.edges X := by rw [he] at ht; norm_num at ht; linarith
  have h₂ : CS.edges X < CS.edges H + 2 := by norm_num at ht; linarith
  unfold CS.edges at h₁ h₂
  exact ⟨by exact_mod_cast h₁, H, d, hle, hcol, by
    have hh : X.edgeFinset.card < H.edgeFinset.card + 2 := by exact_mod_cast h₂
    omega⟩

end StatementCheck

#print axioms StatementCheck.connected_sum
#print axioms StatementCheck.ordinary
#print axioms StatementCheck.same_triplet
#print axioms StatementCheck.triple_coefficient
#print axioms StatementCheck.stronger_triplet
#print axioms StatementCheck.hundred
