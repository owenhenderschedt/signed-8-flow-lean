import Flow8.DevosSeed.ClaimSeven

/-! The positive-parity branch of Claim 5 of DeVos et al., Lemma 6.13.
The two prescribed unbalanced circuits can be removed and reinserted in
succession. Balance of the remainder is enough, so no forest lemma is
needed for this branch. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem CircuitOn.degree_zero_of_not_mem {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {v : V} (hv : v ∉ X) : G.subgraphDegree C v = 0 := by
  by_contra hZero
  obtain ⟨⟨e,b⟩, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hZero)
  have h := Finset.mem_filter.mp he
  have hEndpoints := G.mem_edgesInside.mp (hC.inside (Finset.mem_product.mp h.1).1)
  have hEq : G.vertex e b = v := h.2
  cases b
  · exact hv (hEq ▸ hEndpoints.2.1)
  · exact hv (hEq ▸ hEndpoints.2.2)

/-- In a larger selected subgraph, a circuit all of whose vertices still
have degree two is closed under all incident ambient edges. -/
theorem CircuitOn.mem_of_adj_of_degree_le_two {A C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hCA : C ⊆ A)
    (hDeg : ∀ v ∈ X, G.subgraphDegree A v ≤ 2)
    {v w : V} (hv : v ∈ X) (hAdj : (G.underlyingOn (↑A : Set E)).Adj v w) :
    w ∈ X := by
  obtain ⟨_, e, he, b, h₀, h₁⟩ := hAdj
  have hEq : G.subgraphDegree C (G.vertex e b) = G.subgraphDegree A (G.vertex e b) := by
    rw [h₀]
    have hLe := G.subgraphDegree_mono hCA v
    have hHi := hDeg v hv
    rw [hC.degree v hv] at *
    omega
  have hEdge := G.endpoint_mem_of_same_subgraphDegree hCA he b hEq
  have hIn := G.mem_edgesInside.mp (hC.inside hEdge)
  cases b
  · exact h₁ ▸ hIn.2.2
  · exact h₁ ▸ hIn.2.1

/-- A degree-two circuit in a connected support occupies its entire
vertex set. -/
theorem CircuitOn.vertices_eq_of_degree_le_two_connected
    {A C : Finset E} {U X : Finset V}
    (hC : G.CircuitOn C X) (hCA : C ⊆ A) (hXU : X ⊆ U) (hA : G.ConnectedOn A U)
    (hDeg : ∀ v ∈ X, G.subgraphDegree A v ≤ 2) : X = U := by
  apply Finset.Subset.antisymm hXU
  intro v hv
  obtain ⟨x, hx⟩ := hC.nonempty
  let H := G.underlyingOn (↑A : Set E)
  have hCon : (H.induce (↑U : Set V)).Connected := hA
  obtain ⟨p⟩ := hCon.preconnected ⟨x,hXU hx⟩ ⟨v,hv⟩
  let emb : H.induce (↑U : Set V) →g H := { toFun := Subtype.val, map_rel' := id }
  have hw : H.Walk x v := p.map emb
  have hProp {u w : V} (q : H.Walk u w) : u ∈ X → w ∈ X := by
    induction q with
    | nil => exact id
    | cons h _ ih =>
      exact fun hu => ih (hC.mem_of_adj_of_degree_le_two G hCA hDeg hu h)
  exact hProp hw hx

/-- For any concrete unbalanced circuit, its signature is recorded as
binary parity one. -/
theorem CircuitOn.negativeParity_one_of_unbalanced {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hUn : ¬ G.BalancedOn C) : G.negativeParityOn C = 1 := by
  have hDeg (v : V) : G.subgraphDegree C v ≤ 3 := by
    by_cases hv : v ∈ X
    · rw [hC.degree v hv]
      decide
    · rw [hC.degree_zero_of_not_mem G hv]
      decide
  obtain ⟨D,hDC,Y,hD⟩ := G.exists_oddCircuit_of_unbalanced C hDeg hUn
  have hYX : Y ⊆ X := by
    intro y hy
    obtain ⟨e,he,b,hEq⟩ := hD.1.incident_at G hy
    have hi := G.mem_edgesInside.mp (hC.inside (hDC he))
    cases b
    · exact hEq ▸ hi.2.1
    · exact hEq ▸ hi.2.2
  have hEq := hD.1.vertices_eq_of_degree_le_two_connected G hDC hYX hC.connected
    (fun v hv => le_of_eq (hC.degree v (hYX hv)))
  have hCD : C ⊆ D := by
    intro e he
    have hx := (G.mem_edgesInside.mp (hC.inside he)).2.1
    apply G.endpoint_mem_of_same_subgraphDegree hDC he false
    rw [hC.degree _ hx, hD.1.degree _ (hEq.symm ▸ hx)]
  have hEqD := hDC.antisymm hCD
  rw [← hEqD]
  exact hD.negativeParity_one G

/-- If every vertex outside a vertex set has ambient degree at most two,
no circuit can survive outside that set when the ambient support is
connected and has a vertex in the set. -/
theorem balanced_outside_of_connected_cubic_cover
    {A : Finset E} {U X : Finset V}
    (hA : G.ConnectedOn A U) (hIn : A ⊆ G.edgesInside A U)
    (hMeet : ∃ v ∈ X, v ∈ U)
    (hCover : ∀ v ∉ X, G.subgraphDegree A v ≤ 2) :
    G.BalancedOn (G.outsideSupport A X) := by
  by_contra hNot
  let B := G.outsideSupport A X
  obtain ⟨C,Y,hCB,hC,_⟩ := G.exists_unbalanced_circuitOn B hNot
  have hCA := hCB.trans (G.outsideSupport_subset A X)
  have hXClear := Finset.disjoint_left.mp (hC.disjoint_of_subset_outsideSupport G hCB)
  have hYU : Y ⊆ U := by
    intro v hv
    obtain ⟨e,he,b,hv'⟩ := hC.incident_at G hv
    have hE := (G.mem_edgesInside.mp (hIn (hCA he))).2
    cases b
    · exact hv' ▸ hE.1
    · exact hv' ▸ hE.2
  have hYEq : Y = U := hC.vertices_eq_of_degree_le_two_connected G hCA hYU hA
    (fun v hv => hCover v (fun hX => hXClear hX hv))
  obtain ⟨v,hvX,hvU⟩ := hMeet
  exact hXClear hvX (hYEq.symm ▸ hvU)

theorem outsideSupport_outsideSupport {A : Finset E} {X Y : Finset V} :
    G.outsideSupport (G.outsideSupport A X) Y = G.outsideSupport A (X ∪ Y) := by
  ext e
  simp only [outsideSupport, Finset.mem_filter, Finset.mem_union, not_or]
  tauto

/-- If the outside of two disjoint unbalanced circuits is balanced, the
minimum bad target cannot prescribe even negative support parity. -/
theorem MinimalBadWatering.claim_five_even_of_balanced_outside
    {special : Finset E → Prop} {A C D : Finset E} {X Y : Finset V}
    (h : G.MinimalBadWatering special A (some 0))
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCUn : ¬ G.BalancedOn C) (hDUn : ¬ G.BalancedOn D) (hDis : Disjoint X Y)
    (hBal : G.BalancedOn (G.outsideSupport A (X ∪ Y))) : False := by
  let A₁ := G.outsideSupport A X
  let B := G.outsideSupport A₁ Y
  have hRemC : G.RemovableCircuitOn A C X := ⟨hCA, hC, Or.inl hCUn⟩
  have hSubD : D ⊆ A₁ := by
    intro e he
    have hE := (G.mem_edgesInside.mp (hD.inside he)).2
    exact Finset.mem_filter.mpr ⟨hDA he,
      fun hn => Finset.disjoint_left.mp hDis hn hE.1,
      fun hn => Finset.disjoint_left.mp hDis hn hE.2⟩
  have hRemD : G.RemovableCircuitOn A₁ D Y := ⟨hSubD, hD, Or.inl hDUn⟩
  have hBA : B ⊂ A :=
    (G.outsideSupport_subset A₁ Y).trans_ssubset (hRemC.outside_ssubset G)
  have hBalB : G.BalancedOn B := by
    change G.BalancedOn (G.outsideSupport (G.outsideSupport A X) Y)
    rwa [G.outsideSupport_outsideSupport]
  obtain ⟨w⟩ := (G.wateringTargetOn_none_iff B).mp (h.smaller B hBA none trivial)
  obtain ⟨w₁, _, hw₁⟩ := G.watering_extend_removable hRemD w
    (fun v => (G.subgraphDegree_mono (G.outsideSupport_subset A X) v).trans
      (h.shrubbery.subcubic v))
  obtain ⟨f, _, hf⟩ := G.watering_extend_removable hRemC w₁ h.shrubbery.subcubic
  have h₁ := G.watering_extended_parity (G.circuitShore_of_circuitOn hD hSubD) w w₁ hw₁
  have h₂ := G.watering_extended_parity (G.circuitShore_of_circuitOn hC hCA) w₁ f hf
  rw [w.negativeParityOn_zero_of_balanced G hBalB, zero_add,
    hD.negativeParity_one_of_unbalanced G hDUn] at h₁
  rw [h₁, hC.negativeParity_one_of_unbalanced G hCUn] at h₂
  exact h.bad ((G.wateringTargetOn_some_iff A 0).mpr ⟨f, h₂.trans (by decide)⟩)

/-- Claim 5 in the branch in which the prescribed sign is positive. -/
theorem MinimalBadWatering.claim_five_even
    {special : Finset E → Prop} {A C D : Finset E} {U X Y : Finset V}
    (h : G.MinimalBadWatering special A (some 0))
    (hA : G.ConnectedOn A U) (hIn : A ⊆ G.edgesInside A U)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCUn : ¬ G.BalancedOn C) (hDUn : ¬ G.BalancedOn D) (hDis : Disjoint X Y)
    (hCover : ∀ v, G.subgraphDegree A v = 3 → v ∈ X ∪ Y) : False := by
  apply h.claim_five_even_of_balanced_outside G hCA hDA hC hD hCUn hDUn hDis
  apply G.balanced_outside_of_connected_cubic_cover hA hIn
  · obtain ⟨x,hx⟩ := hC.nonempty
    obtain ⟨e,he,b,hEq⟩ := hC.incident_at G hx
    have hm := (G.mem_edgesInside.mp (hIn (hCA he))).2
    refine ⟨x, Finset.mem_union_left Y hx, ?_⟩
    cases b
    · exact hEq ▸ hm.1
    · exact hEq ▸ hm.2
  · intro v hv
    have hn : G.subgraphDegree A v ≠ 3 := fun he => hv (hCover v he)
    have hMax := h.shrubbery.subcubic v
    omega

end Flow8.SignedGraph
