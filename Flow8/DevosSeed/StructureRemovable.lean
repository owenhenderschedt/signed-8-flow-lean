import Flow8.DevosSeed.UnbalancedCircuits
import Flow8.DevosSeed.LinkageCycle
import Flow8.DevosSeed.Removable

/-! The two-connected balanced case of the shrubbery removable-circuit
argument. The circuit is lifted back to actual signed edge identities. -/

namespace Flow8.SignedGraph

open scoped BigOperators
open SimpleGraph

variable {V E : Type*} [DecidableEq V] (G : SignedGraph V E)

/-- Lift a simple-graph cycle to a concrete circuit without changing its
visited vertex set. Parallel edge identities are not collapsed in the
result. -/
theorem concrete_circuit_of_underlying_cycle (A : Finset E) {u : V}
    (c : (G.underlyingOn (↑A : Set E)).Walk u u) (hc : c.IsCycle) :
    ∃ C X, C ⊆ A ∧ G.CircuitOn C X ∧ ∀ v, v ∈ X ↔ v ∈ c.support := by
  classical
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | @cons _ b _ adj p =>
    have hadj := adj
    obtain ⟨_, e, he, o, h₁, h₂⟩ := hadj
    have hTail : p.IsPath := Walk.IsPath.mk' (by
      simpa only [Walk.support_cons, List.tail_cons] using hc.support_nodup)
    have hNo : s(u, b) ∉ p.edges := by
      have h := hc.isTrail.edges_nodup
      exact (List.nodup_cons.mp h).1
    have hEnds : G.unorderedEnds e = s(u, b) := by
      cases o
      · exact Sym2.eq_iff.mpr (Or.inl ⟨h₁, h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨h₂, h₁⟩)
    have hVerts (z : V) : z ∈ p.support ↔ z ∈ (Walk.cons adj p).support := by
      rw [Walk.support_cons, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact p.end_mem_support
        · exact h
    let H := G.underlyingOn (↑A : Set E)
    have liftPath (r : H.Walk (G.vertex e false) (G.vertex e true))
        (hr : r.IsPath) (hR : G.unorderedEnds e ∉ r.edges)
        (hV : ∀ z, z ∈ r.support ↔ z ∈ p.support) :
        ∃ C X, C ⊆ A ∧ G.CircuitOn C X ∧ ∀ z, z ∈ X ↔ z ∈ (Walk.cons adj p).support := by
      obtain ⟨q, hqv, hqe, hqA⟩ := G.exists_lift_supported_walk A r
      have hQV : q.vertices.Nodup := hqv ▸ hr.support_nodup
      have hQE : q.edges.Nodup := by
        apply List.Nodup.of_map G.unorderedEnds
        rw [hqe]
        exact hr.isTrail.edges_nodup
      have hEN : e ∉ q.edges := by
        intro hmem
        apply hR
        rw [← hqe]
        exact List.mem_map_of_mem hmem
      refine ⟨insert e q.edges.toFinset, q.vertices.toFinset, ?_,
        G.circuitOn_insert_closing e q hQV hQE hEN, ?_⟩
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hm
        · exact he
        · exact hqA f (List.mem_toFinset.mp hm)
      · intro z
        rw [List.mem_toFinset, hqv]
        exact (hV z).trans (hVerts z)
    cases o
    · change G.vertex e true = b at h₂
      let r := p.reverse.copy h₁.symm h₂.symm
      apply liftPath r
      · exact Walk.IsPath.mk' (by simp [r, hTail.support_nodup])
      · simpa [r, hEnds] using hNo
      · intro z
        simp [r]
    · change G.vertex e false = b at h₂
      let r := p.copy h₂.symm h₁.symm
      apply liftPath r
      · exact Walk.IsPath.mk' (by simp [r, hTail.support_nodup])
      · simpa [r, hEnds] using hNo
      · intro z
        simp [r]

variable [Fintype E]

/-- A connected balanced induced shore pays for (S3) using only its
external cut or its degree defects. In particular if the cut has size at
most three and vertices have degree at least two, a degree-two vertex is
present. -/
theorem balanced_shrubbery_shore_cut_plus_degreeTwo (A : Finset E) (X : Finset V)
    (hShrub : G.ShrubberyOn A)
    (hConn : G.ConnectedOn (G.edgesInside A X) X) (hSize : 2 ≤ X.card)
    (hMin : ∀ v ∈ X, 2 ≤ G.subgraphDegree A v) (hBal : G.BalancedOn (G.edgesInside A X)) :
    4 ≤ (G.boundaryOn A X).card + (X.filter fun v => G.subgraphDegree A v = 2).card := by
  classical
  obtain ⟨s, hs, hp⟩ := hBal
  have hd := hShrub.density (G.edgesInside A X) X s (Finset.Subset.refl _) hConn hSize hs hp
  have hsum := (G.shrubbery_density_iff A X s (fun v _ => hShrub.subcubic v)).mp hd
  have hIncomp : G.incompatibleInside A X s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have h := Finset.mem_filter.mp he
    exact h.2 (hp e h.1)
  rw [hIncomp, Finset.card_empty, Nat.mul_zero, add_zero] at hsum
  rw [Finset.card_filter]
  convert hsum using 1
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hlo := hMin v hv
  have hhi := hShrub.subcubic v
  split <;> omega

/-- A balanced connected shrubbery with no vertices below degree two
has at least four degree-two vertices. The count is on its supported
vertex shore, not the unused ambient vertices. -/
theorem balanced_shrubbery_degreeTwo_count (A : Finset E) (X : Finset V)
    (hShrub : G.ShrubberyOn A) (hInside : A ⊆ G.edgesInside A X)
    (hConn : G.ConnectedOn A X) (hSize : 2 ≤ X.card)
    (hMin : ∀ v ∈ X, 2 ≤ G.subgraphDegree A v) (hBal : G.BalancedOn A) :
    4 ≤ (X.filter fun v => G.subgraphDegree A v = 2).card := by
  classical
  obtain ⟨s, hs, hp⟩ := hBal
  have hd := hShrub.density A X s hInside hConn hSize hs hp
  have hsum :=
    (G.shrubbery_density_iff A X s (fun v _ => hShrub.subcubic v)).mp hd
  have hBound : G.boundaryOn A X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have ⟨heA, heN⟩ := G.mem_boundaryOn.mp he
    have ⟨_, h₁, h₂⟩ := G.mem_edgesInside.mp (hInside heA)
    exact heN (propext ⟨fun _ => h₂, fun _ => h₁⟩)
  have hIncomp : G.incompatibleInside A X s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have h := Finset.mem_filter.mp he
    exact h.2 (hp e (G.mem_edgesInside.mp h.1).1)
  rw [hBound, hIncomp, Finset.card_empty, zero_add, Nat.mul_zero, add_zero] at hsum
  rw [Finset.card_filter]
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro v hv
  have hlo := hMin v hv
  have hhi := hShrub.subcubic v
  split <;> omega

/-- Any balanced two-connected shrubbery has a removable cycle containing
two distinct degree-two vertices. The linked vertices are found in its
ambient incidence multigraph, not by counting simple-graph degrees. -/
theorem exists_removable_of_balanced_twoConnected (A : Finset E) (X : Finset V)
    (hShrub : G.ShrubberyOn A) (hInside : A ⊆ G.edgesInside A X)
    (hSize : 2 ≤ X.card)
    (hTwo : Flow8.DevosSeed.Linkage.TwoConnected ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)))
    (hMin : ∀ v ∈ X, 2 ≤ G.subgraphDegree A v) (hBal : G.BalancedOn A) :
    ∃ C Y, Y ⊆ X ∧ G.RemovableCircuitOn A C Y := by
  classical
  let H := G.underlyingOn (↑A : Set E)
  let K := H.induce (↑X : Set V)
  have hXNon : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw⟩ := hXNon
  letI : Nonempty ↥(↑X : Set V) := ⟨⟨w, hw⟩⟩
  have hc : G.ConnectedOn A X := ⟨hTwo.connected⟩
  have hCount := G.balanced_shrubbery_degreeTwo_count A X hShrub hInside hc hSize hMin hBal
  have hone : 1 < (X.filter fun v => G.subgraphDegree A v = 2).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hone
  have ⟨hxX, hxD⟩ := Finset.mem_filter.mp hx
  have ⟨hyX, hyD⟩ := Finset.mem_filter.mp hy
  let u : ↥(↑X : Set V) := ⟨x, hxX⟩
  let v : ↥(↑X : Set V) := ⟨y, hyX⟩
  have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨p, hp, hv⟩ := Flow8.DevosSeed.Linkage.exists_cycle_through_two K hTwo huv
  let emb : K →g H := { toFun := Subtype.val, map_rel' := id }
  let r := p.map emb
  have hr : r.IsCycle := hp.map Subtype.val_injective
  obtain ⟨C, Y, hCA, hCY, hY⟩ := G.concrete_circuit_of_underlying_cycle A r hr
  have hYX : Y ⊆ X := by
    intro z hz
    have h := (hY z).mp hz
    change z ∈ (p.map emb).support at h
    rw [Walk.support_map] at h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact t.property
  have hxY : x ∈ Y := (hY x).mpr r.start_mem_support
  have hyY : y ∈ Y := by
    apply (hY y).mpr
    change y ∈ (p.map emb).support
    rw [Walk.support_map]
    exact List.mem_map_of_mem hv
  have hCountY : 2 ≤ (Y.filter fun z => G.subgraphDegree A z = 2).card :=
    Finset.one_lt_card.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hxY, hxD⟩, y, Finset.mem_filter.mpr ⟨hyY, hyD⟩, hxy⟩
  obtain ⟨s, hs, hpA⟩ := hBal
  refine ⟨C, Y, hYX, hCA, hCY, Or.inr ⟨s, hs, (fun e he => hpA e (hCA he)), ?_⟩⟩
  omega

theorem exists_removable_of_twoConnected (A : Finset E) (X : Finset V)
    (hShrub : G.ShrubberyOn A) (hInside : A ⊆ G.edgesInside A X)
    (hSize : 2 ≤ X.card)
    (hTwo : Flow8.DevosSeed.Linkage.TwoConnected ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)))
    (hMin : ∀ v ∈ X, 2 ≤ G.subgraphDegree A v) :
    ∃ C Y, Y ⊆ X ∧ G.RemovableCircuitOn A C Y := by
  classical
  by_cases hB : G.BalancedOn A
  · exact G.exists_removable_of_balanced_twoConnected A X hShrub hInside hSize hTwo hMin hB
  · obtain ⟨C, Y, hSub, hC, hUnbal⟩ := G.exists_unbalanced_circuitOn A hB
    refine ⟨C, Y, ?_, hSub, hC, Or.inl hUnbal⟩
    intro v hv
    have hvpos : 0 < G.subgraphDegree C v := by rw [hC.degree v hv]; decide
    obtain ⟨⟨e,b⟩, h⟩ := Finset.card_pos.mp hvpos
    have h' := Finset.mem_filter.mp h
    have hb := (Finset.mem_product.mp h'.1).1
    have he := G.mem_edgesInside.mp (hInside (hSub hb))
    have hEq : G.vertex e b = v := h'.2
    cases b
    · exact hEq ▸ he.2.1
    · exact hEq ▸ he.2.2

omit [Fintype E] in
theorem concrete_circuit_through_two_of_twoConnected (A : Finset E) (X : Finset V)
    (hTwo : Flow8.DevosSeed.Linkage.TwoConnected ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)))
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    ∃ C Y, C ⊆ A ∧ Y ⊆ X ∧ G.CircuitOn C Y ∧ x ∈ Y ∧ y ∈ Y := by
  classical
  let H := G.underlyingOn (↑A : Set E)
  let K := H.induce (↑X : Set V)
  let u : ↥(↑X : Set V) := ⟨x, hx⟩
  let v : ↥(↑X : Set V) := ⟨y, hy⟩
  have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨p, hp, hv⟩ := Flow8.DevosSeed.Linkage.exists_cycle_through_two K hTwo huv
  let emb : K →g H := { toFun := Subtype.val, map_rel' := id }
  let r := p.map emb
  have hr : r.IsCycle := hp.map Subtype.val_injective
  obtain ⟨C, Y, hCA, hCY, hY⟩ := G.concrete_circuit_of_underlying_cycle A r hr
  refine ⟨C, Y, hCA, ?_, hCY, (hY x).mpr r.start_mem_support, ?_⟩
  · intro z hz
    have h := (hY z).mp hz
    change z ∈ (p.map emb).support at h
    rw [Walk.support_map] at h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact t.property
  · apply (hY y).mpr
    change y ∈ (p.map emb).support
    rw [Walk.support_map]
    exact List.mem_map_of_mem hv

/-- A balanced induced shore of a subcubic shrubbery with at most two
exits contains a removable circuit, provided its internal graph is
two-connected and all ambient degrees in the shore are at least two. -/
theorem exists_removable_of_balanced_twoCut_shore (A : Finset E) (X : Finset V)
    (hShrub : G.ShrubberyOn A) (hSize : 2 ≤ X.card)
    (hCut : (G.boundaryOn A X).card ≤ 2)
    (hTwo : Flow8.DevosSeed.Linkage.TwoConnected
      ((G.underlyingOn (↑(G.edgesInside A X) : Set E)).induce (↑X : Set V)))
    (hMin : ∀ v ∈ X, 2 ≤ G.subgraphDegree A v) (hBal : G.BalancedOn (G.edgesInside A X)) :
    ∃ C Y, C ⊆ G.edgesInside A X ∧ Y ⊆ X ∧ G.RemovableCircuitOn A C Y := by
  classical
  let B := G.edgesInside A X
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  letI : Nonempty ↥(↑X : Set V) := ⟨⟨w, hw⟩⟩
  have hConn : G.ConnectedOn B X := ⟨hTwo.connected⟩
  have hCount := G.balanced_shrubbery_shore_cut_plus_degreeTwo A X hShrub hConn hSize hMin hBal
  have hn : 1 < (X.filter fun v => G.subgraphDegree A v = 2).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hn
  have ⟨hxX, hxD⟩ := Finset.mem_filter.mp hx
  have ⟨hyX, hyD⟩ := Finset.mem_filter.mp hy
  obtain ⟨C, Y, hCB, hYX, hCY, hxY, hyY⟩ :=
    G.concrete_circuit_through_two_of_twoConnected B X hTwo hxX hyX hxy
  have hCountY : 2 ≤ (Y.filter fun z => G.subgraphDegree A z = 2).card :=
    Finset.one_lt_card.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hxY, hxD⟩, y, Finset.mem_filter.mpr ⟨hyY, hyD⟩, hxy⟩
  obtain ⟨s, hs, hp⟩ := hBal
  refine ⟨C, Y, hCB, hYX, (hCB.trans (Finset.filter_subset _ _)), hCY,
    Or.inr ⟨s, hs, (fun e he => hp e (hCB he)), ?_⟩⟩
  omega

end Flow8.SignedGraph
