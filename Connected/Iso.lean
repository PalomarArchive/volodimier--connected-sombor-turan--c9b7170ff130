module

public import Connected.Counts

@[expose] public section

/-!
The connected-set score depends only on the unlabelled graph. Relabelling by
a graph isomorphism maps each induced graph to an isomorphic graph, and
preserves the full-graph degrees in its weight.
-/

noncomputable section
namespace CS
open Finset SimpleGraph

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

private def restrictIso (e : G ≃g H) (s : Finset V) :
    G.induce (s : Set V) ≃g H.induce (↑(s.map e.toEquiv.toEmbedding) : Set W) where
  toEquiv := Equiv.subtypeEquiv e.toEquiv (fun _ => (mem_map' e.toEquiv.toEmbedding).symm)
  map_rel_iff' := fun {_ _} => e.map_rel_iff

private lemma map_set {k : ℕ} (e : G ≃g H) (s : Finset V) (hs : s ∈ sets G k) :
    s.map e.toEquiv.toEmbedding ∈ sets H k := by
  rw [mem_sets_iff, Finset.card_map, ← (restrictIso e s).connected_iff]
  exact (mem_sets_iff G).mp hs

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Every isomorphism preserves all connected-set scores. -/
theorem score_iso (e : G ≃g H) (k : ℕ) : score G k = score H k := by
  unfold score
  refine sum_bij (fun s _ => s.map e.toEquiv.toEmbedding)
    (map_set e) (fun _ _ _ _ he => Finset.map_inj.mp he) ?_ ?_
  · intro s hs
    refine ⟨_, map_set e.symm s hs, ?_⟩
    ext y
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    change e (e.symm y) ∈ s ↔ y ∈ s
    rw [e.apply_symm_apply]
  · intro s _
    rw [weight, weight, sum_map]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    change (G.degree x : ℝ)^2 = (H.degree (e x) : ℝ)^2
    rw [e.degree_eq]

/-- Every isomorphism preserves the edge count. -/
theorem edges_iso (e : G ≃g H) : edges G = edges H := by
  rw [edges, edges, e.card_edgeFinset_eq]

end CS
