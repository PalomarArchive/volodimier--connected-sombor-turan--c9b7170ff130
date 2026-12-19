module

public import Connected.Balance
public import Connected.Domination

@[expose] public section

/-!
For connected pairs the squared weights sum to the third degree moment.
We compare this moment after subtracting twice the edge count.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r : ℕ}

private def cubeAdj (a : ℕ) : ℝ := (a : ℝ)^3 - a

private theorem mono_cubeAdj : Monotone cubeAdj := by
  refine monotone_nat_of_le_succ fun a => ?_
  unfold cubeAdj
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) a]

private theorem transfer_cubeAdj (x y : ℕ) (hxy : y + 2 ≤ x) (h : x + y ≤ n) :
    (x : ℝ) * cubeAdj (n-x) + (y : ℝ) * cubeAdj (n-y) ≤
    ((x-1 : ℕ) : ℝ) * cubeAdj (n-(x-1)) + ((y+1 : ℕ) : ℝ) * cubeAdj (n-(y+1)) := by
  unfold cubeAdj
  rw [Nat.cast_sub (show x ≤ n by omega), Nat.cast_sub (show y ≤ n by omega),
    Nat.cast_sub (show x-1 ≤ n by omega), Nat.cast_sub (show y+1 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ x by omega)]
  push_cast
  have ha : (y : ℝ) + 2 ≤ x := by exact_mod_cast hxy
  have hb : (x : ℝ) + y ≤ n := by exact_mod_cast h
  let u := (x : ℝ) - y - 1
  let p := (n : ℝ) - x - y
  have hu : 1 ≤ u := by unfold u; linarith
  have hp : 0 ≤ p := by unfold p; linarith
  have hu2 : 0 ≤ u^2 - 1 := by nlinarith
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hpos : 0 ≤ u * (u^2 - 1 + 3*p*(n+p)) :=
    mul_nonneg (by linarith) (add_nonneg hu2 (by positivity))
  unfold u p at hpos
  linarith only [hpos]

theorem edge_degree_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, (G.degree v : ℝ)) = 2 * edges G := by
  unfold edges
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  rfl

private theorem cubeAdj_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, cubeAdj (G.degree v)) = (∑ v, (G.degree v : ℝ)^3) - 2 * edges G := by
  unfold cubeAdj
  rw [sum_sub_distrib, edge_degree_sum]

theorem edge_degree_eq {G B : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (h : G = B) (v : Fin n) : G.degree v = B.degree v := by
  subst B
  congr 1
  exact Subsingleton.elim _ _

/-- Every edge of deficit costs at least two units in the sum of cubes of degrees. -/
theorem degree_cube_gap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    2 * (edges (turanGraph n r) - edges G) ≤
      (∑ v, ((turanGraph n r).degree v : ℝ)^3) - ∑ v, (G.degree v : ℝ)^3 := by
  obtain ⟨c,hc⟩ := dominate G hr hG
  let d := colors n r hr
  have hs : (∑ v, cubeAdj (G.degree v)) ≤ ∑ v, cubeAdj ((turanGraph n r).degree v) := by
    refine le_trans (b := ∑ v, cubeAdj ((multi c).degree v))
      (sum_le_sum fun v _ => mono_cubeAdj (hc v)) ?_
    have he : multi d = turanGraph n r := turan_colors _ _ _
    have h' : (∑ v, cubeAdj ((multi c).degree v)) ≤ ∑ v, cubeAdj ((multi d).degree v) := by
      rw [sum_multi, sum_multi]
      exact balance_sum (part c) (part d) (sum_part c) (sum_part d)
        (colors_balanced n r hr) (fun a => (a : ℝ)*cubeAdj (Fintype.card (Fin n) - a))
        (fun x y hxy h => transfer_cubeAdj x y hxy h)
    simpa only [edge_degree_eq he] using h'
  rw [cubeAdj_sum, cubeAdj_sum] at hs
  linarith only [hs]

theorem edge_turan_lower (hr : 3 ≤ r) (v : Fin n) :
    2 * n ≤ 3 * (turanGraph n r).degree v + 2 := by
  let c := colors n r (by omega)
  let a := part c (c v)
  have hc : Balanced (part c) := colors_balanced n r _
  have hs := sum_erase_add univ (part c) (mem_univ (c v))
  rw [sum_part, Fintype.card_fin] at hs
  change _ + a = n at hs
  have hu : 2 * (a-1) ≤ ∑ i ∈ univ.erase (c v), part c i := by
    calc
      _ ≤ (r-1) * (a-1) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _ ∈ univ.erase (c v), (a-1) := by
        rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      _ ≤ _ := sum_le_sum fun i _ => Nat.sub_le_iff_le_add.mpr (hc _ _)
  have he : multi c = turanGraph n r := turan_colors _ _ _
  have hd : (turanGraph n r).degree v = n - a := by
    simpa only [edge_degree_eq he, Fintype.card_fin] using multi_degree c v
  omega

theorem edge_z_exists (hn : 3 ≤ n) (hr : 3 ≤ r) :
    ∃ z : ℝ, (4*(n:ℝ)-1)/6 ≤ z ∧
      ∀ v, z - 1/2 ≤ ((turanGraph n r).degree v : ℝ) ∧
        ((turanGraph n r).degree v : ℝ) ≤ z + 1/2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let B := turanGraph n r
  obtain ⟨u,_,hu⟩ := exists_min_image univ (fun x => B.degree x) univ_nonempty
  refine ⟨(B.degree u : ℝ) + 1/2, ?_, ?_⟩
  · have h : 2 * (n : ℝ) ≤ 3 * (B.degree u : ℝ) + 2 := by
      exact_mod_cast edge_turan_lower hr u
    linarith only [h]
  · have hb := degrees_balanced _ (colors_balanced n r (by omega))
    have he : ∀ i j, B.degree i ≤ B.degree j + 1 := by
      simpa only [edge_degree_eq (turan_colors n r (by omega))] using hb
    intro v
    have hu' : (B.degree u : ℝ) ≤ B.degree v := by exact_mod_cast hu v (mem_univ _)
    have hv' : (B.degree v : ℝ) ≤ (B.degree u : ℝ) + 1 := by exact_mod_cast he v u
    change _ ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ _
    constructor <;> linarith only [hu',hv']

/-- Truncate the midpoint at the largest permitted vertex degree. -/
theorem edge_z_bounded (hn : 3 ≤ n) (hr : 3 ≤ r) :
    ∃ z : ℝ, (4*(n:ℝ)-1)/6 ≤ z ∧ z ≤ (n:ℝ) - 1 ∧
      ∀ v, z - 1/2 ≤ ((turanGraph n r).degree v : ℝ) ∧
        ((turanGraph n r).degree v : ℝ) ≤ z + 1/2 := by
  obtain ⟨z,hz,hd⟩ := edge_z_exists hn hr
  by_cases hu : z ≤ (n : ℝ) - 1
  · exact ⟨z, hz, hu, hd⟩
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨(n:ℝ)-1, by linarith, le_rfl, ?_⟩
  intro v
  have hv : (turanGraph n r).degree v + 1 ≤ n := by
    apply Nat.succ_le_of_lt
    simpa only [Fintype.card_fin] using (turanGraph n r).degree_lt_card_verts v
  have hv' : ((turanGraph n r).degree v : ℝ) + 1 ≤ n := by exact_mod_cast hv
  constructor <;> linarith only [hu, (hd v).1, hv']

end CS
