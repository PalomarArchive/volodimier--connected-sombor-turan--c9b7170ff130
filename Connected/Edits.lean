module

public import Connected.Balance

@[expose] public section

/-!
# Balancing the partition with few edits

Of all balanced colourings, choose one that changes as few vertices as
possible. Each change goes from a colour with an excess to one with a
shortage. The sum of squared part sizes controls the number of changes.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {n r : ℕ}

private def changes (c d : Fin n → Fin r) : Finset (Fin n) :=
  univ.filter (fun v => c v ≠ d v)

private lemma change_mem {c d : Fin n → Fin r} {v : Fin n} :
    v ∈ changes c d ↔ c v ≠ d v := by simp [changes]

private lemma fix_part (d : Fin n → Fin r) (v : Fin n) (i j : Fin r) :
    part (Function.update d v i) j + (if d v = j then 1 else 0) =
    part d j + (if i = j then 1 else 0) := by
  unfold part
  rw [card_filter, card_filter, ← add_sum_erase _ _ (mem_univ v),
    ← add_sum_erase _ (fun x => if d x = j then 1 else 0) (mem_univ v)]
  rw [Function.update_self]
  have hs : (∑ x ∈ univ.erase v, if Function.update d v i x = j then 1 else 0) =
      ∑ x ∈ univ.erase v, if d x = j then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (mem_erase.mp hx).1]
  rw [hs]
  omega

private lemma fix_balanced (d : Fin n → Fin r) (hd : Balanced (part d))
    (v : Fin n) (i : Fin r) (hi : part d i < part d (d v)) :
    Balanced (part (Function.update d v i)) := by
  have hne : d v ≠ i := by intro h; rw [h] at hi; omega
  have hx (j : Fin r) : part (Function.update d v i) j = part d j ∨
      part (Function.update d v i) j = part d (d v) ∨
      part (Function.update d v i) j = part d i := by
    have H := fix_part d v i j
    have := hd (d v) i
    by_cases h : d v = j
    · subst j
      simp only [↓reduceIte, ite_eq_right hne.symm] at H
      omega
    by_cases h' : i = j
    · subst j
      simp only [↓reduceIte, ite_eq_right h] at H
      omega
    · simp only [ite_eq_right h, ite_eq_right h', add_zero] at H
      exact Or.inl H
  intro j k
  rcases hx j with h|h|h <;> rcases hx k with h'|h'|h' <;>
    rw [h, h'] <;> exact hd _ _

private lemma no_chain (c d : Fin n → Fin r) (hd : Balanced (part d))
    (hmin : ∀ a : Fin n → Fin r, Balanced (part a) → #(changes c d) ≤ #(changes c a))
    (v w : Fin n) (hv : c v ≠ d v) (hw : c w ≠ d w) : c w ≠ d v := by
  intro hc
  let a := fun x => d (Equiv.swap v w x)
  have he : part a = part d := by
    funext j
    unfold part
    rw [card_filter, card_filter]
    exact Equiv.sum_comp (Equiv.swap v w) (fun x => if d x = j then 1 else 0)
  have hsub : changes c a ⊆ changes c d := by
    intro x hx
    by_cases h : x = v
    · subst x; exact change_mem.mpr hv
    by_cases h' : x = w
    · subst x; exact change_mem.mpr hw
    · apply change_mem.mpr
      simpa only [a, Equiv.swap_apply_of_ne_of_ne h h'] using change_mem.mp hx
  have hw' : w ∉ changes c a := by
    rw [change_mem, not_ne_iff]
    simpa [a] using hc
  have hlt : changes c a ⊂ changes c d :=
    (ssubset_iff_of_subset hsub).mpr ⟨w, change_mem.mpr hw, hw'⟩
  exact (not_lt_of_ge (hmin a (by rw [he]; exact hd))) (card_lt_card hlt)

private lemma change_size (c d : Fin n → Fin r) (hd : Balanced (part d))
    (hmin : ∀ a : Fin n → Fin r, Balanced (part a) → #(changes c d) ≤ #(changes c a))
    (v : Fin n) : part d (d v) ≤ part d (c v) := by
  by_contra! h
  let a := Function.update d v (c v)
  have hn : c v ≠ d v := by intro hv; rw [hv] at h; omega
  have hv : v ∉ changes c a := by simp [changes, a]
  have hsub : changes c a ⊆ changes c d := by
    intro x hx
    have hne : x ≠ v := by rintro rfl; exact hv hx
    apply change_mem.mpr
    simpa only [a, Function.update_of_ne hne] using change_mem.mp hx
  have hlt : changes c a ⊂ changes c d :=
    (ssubset_iff_of_subset hsub).mpr ⟨v, change_mem.mpr hn, hv⟩
  exact (not_lt_of_ge (hmin a (fix_balanced d hd v (c v) h))) (card_lt_card hlt)

private lemma by_parts (c : Fin n → Fin r) (f : Fin r → ℝ) :
    (∑ i, f i * (part c i : ℝ)) = ∑ v, f (c v) := by
  conv_rhs => rw [← sum_fiberwise univ c]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _v ∈ univ.filter (fun v => c v = i), f i := by
      rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
    _ = _ := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

private lemma partition_energy (c : Fin n → Fin r) :
    (∑ i, (part c i : ℝ)^2) = (n:ℝ)^2 - 2 * edges (multi c) := by
  have sm : (∑ v, ((multi c).degree v : ℝ)) = 2 * edges (multi c) := by
    unfold edges
    exact_mod_cast (multi c).sum_degrees_eq_twice_card_edges
  have sx : (∑ i, (part c i : ℝ)^2) = ∑ v, (part c (c v) : ℝ) := by
    simpa only [sq] using by_parts c (fun i => (part c i : ℝ))
  rw [← sm, sx, eq_sub_iff_add_eq, ← sum_add_distrib]
  calc
    _ = ∑ _v : Fin n, (n:ℝ) := by
      refine sum_congr rfl fun v _ => ?_
      rw [multi_degree, Fintype.card_fin]
      have h : part c (c v) ≤ n := by
        simpa [part] using card_filter_le univ (fun w => c w = c v)
      rw [Nat.cast_sub h]
      ring
    _ = _ := by simp [sq]

private lemma energy_eq (d : Fin n → Fin r)
    (hd : Balanced (part d)) (hr : 0 < r) :
    edges (multi d) = edges (turanGraph n r) := by
  have he := balanced_sums (part d) (part (colors n r hr)) (sum_part d)
    (sum_part _) hd (colors_balanced n r hr) (fun x => (x:ℝ)^2)
  have ht : edges (multi (colors n r hr)) = edges (turanGraph n r) := by
    congr 1
    exact turan_colors n r hr
  rw [partition_energy, partition_energy, ht] at he
  linarith

private lemma energy_gap (c d : Fin n → Fin r) (hd : Balanced (part d))
    (hmin : ∀ a : Fin n → Fin r, Balanced (part a) → #(changes c d) ≤ #(changes c a)) :
    ∑ i, ((part c i : ℝ) - part d i)^2 ≤ 2 * (edges (multi d) - edges (multi c)) := by
  have hdot : (∑ i, (part d i : ℝ) * part d i) ≤ ∑ i, (part d i : ℝ) * part c i := by
    rw [by_parts, by_parts]
    refine sum_le_sum fun v _ => ?_
    exact_mod_cast change_size c d hd hmin v
  calc
    _ = (∑ i, (part c i : ℝ)^2) - (∑ i, (part d i : ℝ)^2) +
         2 * ((∑ i, (part d i : ℝ) * part d i) - ∑ i, (part d i : ℝ) * part c i) := by
          rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by rw [partition_energy, partition_energy]; linarith

private lemma count_changes (c d : Fin n → Fin r) (hd : Balanced (part d))
    (hmin : ∀ a : Fin n → Fin r, Balanced (part a) → #(changes c d) ≤ #(changes c a)) :
    (2 * (#(changes c d) : ℝ))^2 ≤
      (r:ℝ) * (2 * (edges (multi d) - edges (multi c))) := by
  classical
  let f := fun i : Fin r => if ∃ v, c v ≠ d v ∧ c v = i then (1:ℝ) else -1
  have hf : (∑ i, (f i)^2) = (r:ℝ) := by
    have h (i) : (f i)^2 = 1 := by unfold f; split <;> norm_num
    simp [h]
  have he : ∑ i, f i * ((part c i : ℝ) - part d i) = 2 * (#(changes c d) : ℝ) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, by_parts, by_parts, ← sum_sub_distrib]
    calc
      _ = ∑ v : Fin n, (2:ℝ) * (if c v ≠ d v then 1 else 0) := by
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : c v = d v
        · simp [hv]
        have hl : ∃ w, c w ≠ d w ∧ c w = c v := ⟨v,hv,rfl⟩
        have hr : ¬∃ w, c w ≠ d w ∧ c w = d v := by
          rintro ⟨w, hw, hw'⟩
          exact no_chain c d hd hmin v w hv hw hw'
        norm_num [f, hv, hl, hr]
      _ = _ := by rw [← mul_sum, sum_boole]; rfl
  have hsq := sum_mul_sq_le_sq_mul_sq univ f (fun i => (part c i : ℝ) - part d i)
  rw [he, hf] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left (energy_gap c d hd hmin) (Nat.cast_nonneg _))

private def newEdges (d : Fin n → Fin r) (v : Fin n) : Finset (Sym2 (Fin n)) :=
  ((univ.filter (fun w => d w = d v)).erase v).image (fun w => s(v,w))

private lemma newEdges_bound (d : Fin n → Fin r) (hd : Balanced (part d))
    (hr : 0 < r) (v : Fin n) :
    (#(newEdges d v) : ℝ) ≤ (n:ℝ) / r := by
  have hc : #(newEdges d v) ≤ part d (d v) - 1 := by
    refine le_trans card_image_le ?_
    have hv : v ∈ univ.filter (fun w => d w = d v) := by simp
    rw [card_erase_of_mem hv]
    exact le_rfl
  have he : #(newEdges d v) * r ≤ n := by
    calc
      _ = ∑ _i : Fin r, #(newEdges d v) := by simp [Nat.mul_comm]
      _ ≤ ∑ i, part d i := by
        refine sum_le_sum fun i _ => ?_
        have := hd (d v) i
        omega
      _ = _ := by rw [sum_part, Fintype.card_fin]
  rw [le_div_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)]
  exact_mod_cast he

private lemma internal_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c d : Fin n → Fin r) (hd : Balanced (part d)) (hr : 0 < r) :
    internal G d ≤ internal G c + (#(changes c d) : ℝ) * ((n:ℝ)/r) := by
  have hsub : (G.edgeFinset \ (multi d).edgeFinset) ⊆
      (G.edgeFinset \ (multi c).edgeFinset) ∪ (changes c d).biUnion (newEdges d) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      simp only [mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_union, mem_biUnion, change_mem]
      change G.Adj v w ∧ ¬d v ≠ d w → G.Adj v w ∧ ¬c v ≠ c w ∨ _
      rintro ⟨hvw,hd'⟩
      have hdvw := not_not.mp hd'
      by_cases hv : c v = d v
      · by_cases hw : c w = d w
        · exact Or.inl ⟨hvw, not_not.mpr (hv.trans (hdvw.trans hw.symm))⟩
        · exact Or.inr ⟨w, hw, mem_image.mpr ⟨v,
            mem_erase.mpr ⟨hvw.ne, mem_filter.mpr ⟨mem_univ _, hdvw⟩⟩, Sym2.eq_swap⟩⟩
      · exact Or.inr ⟨v, hv, mem_image.mpr ⟨w,
          mem_erase.mpr ⟨hvw.ne.symm, mem_filter.mpr ⟨mem_univ _, hdvw.symm⟩⟩, rfl⟩⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have he : #((changes c d).biUnion (newEdges d)) ≤
      ∑ v ∈ changes c d, #(newEdges d v) := card_biUnion_le
  have hsum : (∑ v ∈ changes c d, (#(newEdges d v) : ℝ)) ≤
      (#(changes c d) : ℝ) * ((n:ℝ)/r) := by
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := changes c d) (fun v _ => newEdges_bound d hd hr v)
  unfold internal
  apply le_trans _ (add_le_add_right hsum _)
  exact_mod_cast hc.trans (Nat.add_le_add_left he _)

private lemma closest_balanced (c : Fin n → Fin r) (hr : 0 < r) :
    ∃ d : Fin n → Fin r, Balanced (part d) ∧
      ∀ a : Fin n → Fin r, Balanced (part a) → #(changes c d) ≤ #(changes c a) := by
  classical
  let S : Finset (Fin n → Fin r) := univ.filter (fun d => Balanced (part d))
  have hs : S.Nonempty :=
    ⟨colors n r hr, mem_filter.mpr ⟨mem_univ _, colors_balanced n r hr⟩⟩
  obtain ⟨d,hd,hmin⟩ := S.exists_min_image (fun a => #(changes c a)) hs
  have hb : Balanced (part d) := (mem_filter.mp hd).2
  have hmin' (a) (ha : Balanced (part a)) : #(changes c d) ≤ #(changes c a) :=
    hmin a (mem_filter.mpr ⟨mem_univ _, ha⟩)
  exact ⟨d,hb,hmin'⟩

/-- A nearest balanced colouring controls the squared deviations of part sizes. -/
theorem balance_energy (c : Fin n → Fin r) (hr : 0 < r) :
    ∃ d : Fin n → Fin r, Balanced (part d) ∧
      ∑ i, ((part c i : ℝ) - part d i)^2 ≤ 2 * (edges (turanGraph n r) - edges (multi c)) := by
  obtain ⟨d,hb,hmin⟩ := closest_balanced c hr
  refine ⟨d,hb,?_⟩
  rw [← energy_eq d hb hr]
  exact energy_gap c d hb hmin

/-- Retain the cost of class imbalance separately from the edges lost to deletion. -/
theorem edits_partition (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 0 < r) (c : Fin n → Fin r) (hc : internal G c ≤ edges (multi c) - edges G) :
    ∃ d : Fin n → Fin r, Balanced (part d) ∧
      2 * internal G d ≤ 2 * (edges (multi c) - edges G) +
        (n:ℝ) * Real.sqrt (2 * (edges (turanGraph n r) - edges (multi c)) / (r:ℝ)) := by
  obtain ⟨d,hb,hmin'⟩ := closest_balanced c hr
  refine ⟨d, hb, ?_⟩
  have hsq := count_changes c d hb hmin'
  have he := energy_eq d hb hr
  rw [he] at hsq
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  let t := edges (turanGraph n r) - edges (multi c)
  have hm : 2 * (#(changes c d) : ℝ) / r ≤ Real.sqrt (2*t/r) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hr') hr']
    nlinarith only [mul_le_mul_of_nonneg_right hsq hr'.le]
  have hcost : 2 * ((#(changes c d) : ℝ) * ((n:ℝ)/r)) ≤
      (n:ℝ) * Real.sqrt (2*t/r) := by
    convert mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n : (0:ℝ) ≤ n) using 1
    ring
  have hi := internal_bound G c d hb hr
  linarith only [hi,hc,hcost]

/-- A partition satisfying the deletion bound can be rebalanced. Twice the
number of internal edges in the new partition, plus the edge deficit, is the
exact number of edits required to make the resulting complete multipartite graph. -/
theorem edits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 0 < r) (c : Fin n → Fin r) (hc : internal G c ≤ edges (multi c) - edges G) :
    ∃ d : Fin n → Fin r, Balanced (part d) ∧
      2 * internal G d ≤ 2 * (edges (turanGraph n r) - edges G) +
        (n:ℝ) * Real.sqrt (2 * (edges (turanGraph n r) - edges G) / (r:ℝ)) := by
  obtain ⟨d,hb,he⟩ := edits_partition G hr c hc
  refine ⟨d,hb,he.trans ?_⟩
  obtain ⟨a,_,hs⟩ := balance_energy c hr
  have hn := (sum_nonneg (s := univ) (fun i _ => sq_nonneg ((part c i : ℝ) - part a i))).trans hs
  have hl : edges G ≤ edges (multi c) :=
    sub_nonneg.mp ((show 0 ≤ internal G c by unfold internal; positivity).trans hc)
  gcongr; linarith

end CS
