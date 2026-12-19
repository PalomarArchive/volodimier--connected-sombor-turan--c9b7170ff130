module

public import Connected.Model

@[expose] public section

/-!
For any connected induced set of at least two vertices, erasing a given member
leaves a set containing a neighbour of that member. In complete multipartite
graphs this condition suffices. For pairs it suffices in every graph.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {r k : ℕ} {L : ℝ}
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_sets_iff {s : Finset V} :
    s ∈ sets G k ↔ s.card = k ∧ (G.induce (s : Set V)).Connected := by
  classical
  simp [sets]

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma exists_neighbour (hk : 2 ≤ k) {s : Finset V}
    (hs : s ∈ sets G k) {v : V} (hv : v ∈ s) : ∃ x ∈ s, G.Adj v x := by
  obtain ⟨hc, hconn⟩ := (mem_sets_iff G).mp hs
  have : Nontrivial (s : Set V) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp (by omega : 1 < s.card)).coe
  obtain ⟨x, hx⟩ := hconn.preconnected.exists_adj_of_nontrivial ⟨v,hv⟩
  exact ⟨x, x.property, hx⟩

omit [DecidableRel G.Adj] in
theorem mem_sets_two {s : Finset V} :
    s ∈ sets G 2 ↔ ∃ u v, G.Adj u v ∧ s = {u,v} := by
  constructor
  · intro hs
    obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp ((mem_sets_iff G).mp hs).1
    obtain ⟨x,hx,ha⟩ := exists_neighbour G (by decide : 2 ≤ 2) hs (mem_insert_self u _)
    have h : x = v := (mem_singleton.mp ((mem_insert.mp hx).resolve_left ha.ne'))
    exact ⟨u,v,h ▸ ha,rfl⟩
  · rintro ⟨u,v,ha,rfl⟩
    refine (mem_sets_iff G).mpr ⟨card_pair ha.ne, ?_⟩
    let x : (↑({u,v} : Finset V) : Set V) := ⟨u,mem_insert_self _ _⟩
    refine (connected_iff_exists_forall_reachable _).mpr ⟨x,fun y => ?_⟩
    have hy : y.val ∈ ({u,v} : Finset V) := y.property
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with hy | hy
    · have hxy : y = x := Subtype.ext hy
      rw [hxy]
    · apply Adj.reachable
      change G.Adj u y.val
      exact hy.symm ▸ ha

private def incident (k : ℕ) (v : V) : Finset (Finset V) :=
  (sets G k).filter (v ∈ ·)

private def extensions (k : ℕ) (v : V) : Finset (Finset V) :=
  (univ.erase v).powersetCard (k-1) \ ((univ.erase v) \ G.neighborFinset v).powersetCard (k-1)

private lemma card_extensions (k : ℕ) (v : V) :
    ((extensions G k v).card : ℝ) = N (Fintype.card V - 1) (k-1) -
      N (Fintype.card V - 1 - G.degree v) (k-1) := by
  have hn : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne', mem_univ w⟩
  have hp : ((univ.erase v) \ G.neighborFinset v).powersetCard (k-1) ⊆
      (univ.erase v).powersetCard (k-1) := powersetCard_mono sdiff_subset
  rw [extensions, card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp),
    card_powersetCard, card_powersetCard, card_sdiff_of_subset hn, card_neighborFinset_eq_degree,
    card_erase_of_mem (mem_univ v), card_univ]
  rfl

private lemma mem_extensions (v : V) (s : Finset V) :
    s ∈ extensions G k v ↔ s.card = k-1 ∧ v ∉ s ∧ ∃ x ∈ s, G.Adj v x := by
  rw [extensions, mem_sdiff, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, h⟩
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp (fun h' => h ⟨h', hc⟩)
    refine ⟨hc, fun hv => notMem_erase v univ (hs hv), x, hx, ?_⟩
    rw [← G.mem_neighborFinset]
    exact of_not_not fun hnx => hx' (mem_sdiff.mpr ⟨hs hx, hnx⟩)
  · rintro ⟨hc, hv, x, hx, ha⟩
    refine ⟨⟨?_, hc⟩, fun h => (mem_sdiff.mp (h.1 hx)).2 ((G.mem_neighborFinset v x).mpr ha)⟩
    intro y hy
    exact mem_erase.mpr ⟨fun he => hv (he ▸ hy), mem_univ _⟩

private lemma erased_subset (hk : 2 ≤ k) (v : V) :
    (incident G k v).image (fun s => s.erase v) ⊆ extensions G k v := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  obtain ⟨hc, hv⟩ := mem_filter.mp hs
  obtain ⟨x, hx, ha⟩ := exists_neighbour G hk hc hv
  refine (mem_extensions G v _).mpr ⟨?_, notMem_erase _ _, x, mem_erase.mpr ⟨ha.ne', hx⟩, ha⟩
  rw [card_erase_of_mem hv, ((mem_sets_iff G).mp hc).1]

private lemma erased_eq (c : V → Fin r) (hk : 2 ≤ k) (v : V) :
    (incident (multi c) k v).image (fun s => s.erase v) = extensions (multi c) k v := by
  apply Subset.antisymm (erased_subset _ hk _)
  intro t ht
  obtain ⟨hc, hv, x, hx, ha⟩ := (mem_extensions (multi c) v t).mp ht
  refine mem_image.mpr ⟨insert v t, mem_filter.mpr ⟨?_, mem_insert_self _ _⟩, erase_insert hv⟩
  refine (mem_sets_iff _).mpr ⟨by rw [card_insert_of_notMem hv, hc]; omega, ?_⟩
  let S : Set V := ↑(insert v t)
  let a : S := ⟨v, mem_insert_self _ _⟩
  let b' : S := ⟨x, mem_insert_of_mem hx⟩
  change ((multi c).induce S).Connected
  refine (connected_iff_exists_forall_reachable _).mpr ⟨a, fun y => ?_⟩
  by_cases he : c v = c y
  · have hab : ((multi c).induce S).Adj a b' := ha
    refine hab.reachable.trans (Adj.reachable ?_)
    exact fun h => ha (he.trans h.symm)
  · exact Adj.reachable he

omit [DecidableRel G.Adj] in
private lemma erased_card (k : ℕ) (v : V) :
    ((incident G k v).image (fun s => s.erase v)).card = (incident G k v).card := by
  apply card_image_of_injOn
  intro s hs t ht he
  exact (insert_erase (mem_filter.mp hs).2).symm.trans
    ((congrArg (insert v) he).trans (insert_erase (mem_filter.mp ht).2))

private lemma incident_two (v : V) : (incident G 2 v).card = G.degree v := by
  have he : (incident G 2 v).image (fun s => s.erase v) = extensions G 2 v := by
    apply Subset.antisymm (erased_subset _ (by decide) _)
    intro t ht
    obtain ⟨hc,hv,x,hx,ha⟩ := (mem_extensions G v t).mp ht
    refine mem_image.mpr ⟨insert v t, mem_filter.mpr ⟨?_,mem_insert_self _ _⟩, erase_insert hv⟩
    refine (mem_sets_two G).mpr ⟨v,x,ha,?_⟩
    obtain ⟨y, rfl⟩ := card_eq_one.mp hc
    rw [mem_singleton.mp hx]
  have hd : G.degree v < Fintype.card V := degree_lt_card_verts v
  rw [← erased_card, he, ← Nat.cast_inj (R := ℝ), card_extensions]
  simp only [N, Nat.reduceSub, Nat.choose_one_right,
    Nat.cast_sub (by omega : G.degree v ≤ Fintype.card V - 1)]
  ring

omit [DecidableRel G.Adj] in
private lemma by_vertex (k : ℕ) (w : V → ℝ) :
    (∑ s ∈ sets G k, ∑ v ∈ s, w v) =
      ∑ v, ((incident G k v).card : ℝ) * w v := by
  calc
    _ = ∑ s ∈ sets G k, ∑ v, if v ∈ s then w v else 0 := by
      exact sum_congr rfl fun s _ => by rw [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← sum_filter, sum_const, nsmul_eq_mul, incident]

omit [DecidableRel G.Adj] in
private lemma count_m (k : ℕ) :
    (k : ℝ) * m G k = ∑ v, ((incident G k v).card : ℝ) := by
  have h := by_vertex G k (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  have hcard : ∀ s ∈ sets G k, (∑ _v ∈ s, (1 : ℝ)) = k := by
    intro s hs
    simp [((mem_sets_iff G).mp hs).1]
  rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul, mul_comm, m]

private lemma count_Q (k : ℕ) :
    Q G k = ∑ v, ((incident G k v).card : ℝ) * (G.degree v : ℝ)^2 := by
  rw [← by_vertex G k (fun v => (G.degree v : ℝ)^2), Q]
  exact sum_congr rfl fun _ _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- Pair sets count edges. -/
theorem m_two : m G 2 = edges G := by
  have h := count_m G 2
  simp_rw [incident_two G] at h
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h

/-- Each vertex contributes its squared degree to one term per incident edge. -/
theorem Q_two : Q G 2 = ∑ v, (G.degree v : ℝ)^3 := by
  rw [count_Q]
  apply sum_congr rfl
  intro v _
  rw [incident_two]
  ring

private lemma phi_incident (k : ℕ) (L : ℝ) :
    Q G k + (k : ℝ) * L * m G k =
      ∑ v, ((incident G k v).card : ℝ) * ((G.degree v : ℝ)^2 + L) := by
  rw [count_Q, mul_right_comm (k : ℝ), count_m, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm

private lemma phi_extensions (k : ℕ) (L : ℝ) :
    N (Fintype.card V - 1) (k-1) * (Z G + (Fintype.card V : ℝ) * L) -
      ∑ v, b (Fintype.card V) k L (G.degree v) =
    ∑ v, ((extensions G k v).card : ℝ) * ((G.degree v : ℝ)^2 + L) := by
  have hc : (Fintype.card V : ℝ) * L = ∑ _v : V, L := by
    rw [sum_const, nsmul_eq_mul, card_univ]
  rw [Z, hc, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [card_extensions, sub_mul, mul_comm (N (Fintype.card V - 1 - G.degree v) (k-1))]
  rfl

/-- Count a connected set once at each member. Ignoring the connectivity
condition except for the presence of a neighbour yields this upper bound. -/
theorem cap_le (hk : 2 ≤ k) (hL : 0 ≤ L) :
    Q G k + (k : ℝ) * L * m G k ≤
      N (Fintype.card V - 1) (k-1) * (Z G + (Fintype.card V : ℝ) * L) -
      ∑ v, b (Fintype.card V) k L (G.degree v) := by
  rw [phi_incident, phi_extensions]
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _) hL)
  rw [← erased_card, Nat.cast_le]
  exact card_le_card (erased_subset G hk v)

/-- In complete multipartite graphs any set meeting two parts is connected.
Consequently the weighted incidence bound is an equality. -/
theorem cap_multi_eq (c : V → Fin r) (hk : 2 ≤ k) (_hL : 0 ≤ L) :
    Q (multi c) k + (k : ℝ) * L * m (multi c) k =
      N (Fintype.card V - 1) (k-1) * (Z (multi c) + (Fintype.card V : ℝ) * L) -
      ∑ v, b (Fintype.card V) k L ((multi c).degree v) := by
  rw [phi_incident, phi_extensions]
  refine sum_congr rfl fun v _ => ?_
  rw [← erased_card, erased_eq c hk]

end CS
