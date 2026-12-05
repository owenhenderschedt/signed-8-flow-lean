import Flow8.DevosSeed.StructureCircuits

/-! To exclude odd circuit packing it is necessary to exclude disjoint
positive links between the ends of two negative edges. This is the
elementary reduction to the unsigned linkage obstruction. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [DecidableEq V] (G : SignedGraph V E)

/-- An actual-edge trail has odd incidence degree at its two endpoints
when distinct, and even degree elsewhere, counting both ends of loops. -/
theorem subgraphDegree_actualTrail_mod_two [DecidableEq E]
    {u v : V} (w : G.ActualWalk u v) (hw : w.edges.Nodup) (a : V) :
    G.subgraphDegree w.edges.toFinset a % 2 =
      ((if u = a then 1 else 0) + (if v = a then 1 else 0)) % 2 := by
  induction w with
  | nil =>
    simp only [Remaining.Data.Walk.edges, List.toFinset_nil, subgraphDegree,
      Finset.product_eq_sprod, Finset.empty_product, Finset.filter_empty, Finset.card_empty]
    split <;> decide
  | cons e b w ih =>
    simp only [Remaining.Data.Walk.edges, List.nodup_cons] at hw
    simp only [Remaining.Data.Walk.edges, List.toFinset_cons]
    have hd : Disjoint ({e} : Finset E) w.edges.toFinset := by
      simpa using hw.1
    rw [← Finset.singleton_union, G.subgraphDegree_union hd, G.subgraphDegree_singleton]
    have h := ih hw.2
    cases b <;> simp only [Bool.not_false, Bool.not_true] at h ⊢ <;> omega

/-- A negative edge and a positive trail between its ends form an even
support with exactly one negative edge. -/
theorem negative_edge_plus_positive_trail [DecidableEq E] (e : E) (he : G.negative e)
    (w : G.ActualWalk (G.vertex e false) (G.vertex e true)) (hw : w.edges.Nodup)
    (hpos : ∀ f ∈ w.edges, ¬ G.negative f) :
    (∀ a, Even (G.subgraphDegree ({e} ∪ w.edges.toFinset) a)) ∧
      G.negCount ({e} ∪ w.edges.toFinset) = 1 := by
  classical
  have hen : e ∉ w.edges := fun hp => hpos e hp he
  have hd : Disjoint ({e} : Finset E) w.edges.toFinset := by
    simpa using hen
  constructor
  · intro a
    rw [Nat.even_iff, G.subgraphDegree_union hd, G.subgraphDegree_singleton]
    have h := G.subgraphDegree_actualTrail_mod_two w hw a
    omega
  · unfold negCount
    have hEq : Finset.filter G.negative ({e} ∪ w.edges.toFinset) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
      constructor
      · rintro ⟨h | h, hneg⟩
        · exact h
        · exact (hpos f h hneg).elim
      · rintro rfl
        exact ⟨Or.inl rfl, he⟩
    rw [hEq, Finset.card_singleton]

variable [Fintype V] [Fintype E]

/-- Two positive edge-disjoint links between distinct negative edges
produce two vertex-disjoint unbalanced circuits in a subcubic graph. -/
theorem exists_disjoint_oddCircuits_of_positive_links
    (hdeg : ∀ v, G.degree v ≤ 3) {e f : E} (hne : e ≠ f)
    (he : G.negative e) (hf : G.negative f)
    (p : G.ActualWalk (G.vertex e false) (G.vertex e true))
    (q : G.ActualWalk (G.vertex f false) (G.vertex f true))
    (hp : p.edges.Nodup) (hq : q.edges.Nodup)
    (hpp : ∀ g ∈ p.edges, ¬ G.negative g) (hqp : ∀ g ∈ q.edges, ¬ G.negative g)
    (hdisj : ∀ g ∈ p.edges, g ∉ q.edges) :
    ∃ C D X Y, G.OddCircuitOn C X ∧ G.OddCircuitOn D Y ∧ Disjoint C D ∧ Disjoint X Y := by
  classical
  let A := ({e} : Finset E) ∪ p.edges.toFinset
  let B := ({f} : Finset E) ∪ q.edges.toFinset
  obtain ⟨hevenA, hnegA⟩ := G.negative_edge_plus_positive_trail e he p hp hpp
  obtain ⟨hevenB, hnegB⟩ := G.negative_edge_plus_positive_trail f hf q hq hqp
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro g ha hb
    simp only [A, B, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at ha hb
    rcases ha with rfl | ha <;> rcases hb with hb | hb
    · exact hne hb
    · exact hqp _ hb he
    · exact hpp _ ha (hb.symm ▸ hf)
    · exact hdisj _ ha hb
  apply G.exists_disjoint_oddCircuits_of_even_supports A B hdeg hd hevenA hevenB
  · exact ⟨0, hnegA⟩
  · exact ⟨0, hnegB⟩

end Flow8.SignedGraph
