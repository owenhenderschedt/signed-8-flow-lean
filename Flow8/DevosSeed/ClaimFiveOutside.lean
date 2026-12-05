import Flow8.DevosSeed.ClaimFiveArcs
import Flow8.DevosSeed.ClaimFiveLinks
import Flow8.DevosSeed.WateringClaimOneSize

/-! The circuit assembled in Claim 5 has balanced complement. An extra
edge of a surviving circuit at the other original circuit would force
it to follow a link back to the already removed cubic vertices. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem subgraphDegree_eq_three_of_extra_incidence
    {A C : Finset E} {e : E} (hCA : C ⊆ A) (he : e ∈ A) (heC : e ∉ C)
    (i : Bool) (hC : G.subgraphDegree C (G.vertex e i) = 2)
    (hA : G.subgraphDegree A (G.vertex e i) ≤ 3) :
    G.subgraphDegree A (G.vertex e i) = 3 := by
  by_contra hn
  have hl := G.subgraphDegree_mono hCA (G.vertex e i)
  exact heC (G.endpoint_mem_of_same_subgraphDegree hCA he i (by omega))

theorem actual_walk_end_mem_of_step
    {u v : V} (p : G.ActualWalk u v) (P : V → Prop) (hu : P u)
    (hStep : ∀ e ∈ p.edges, ∀ b, G.vertex e b ≠ v →
      P (G.vertex e b) → P (G.vertex e (!b))) :
    P v := by
  induction p with
  | nil => exact hu
  | @cons e b w t ih =>
    by_cases h : G.vertex e b = w
    · exact h ▸ hu
    · exact ih (hStep e List.mem_cons_self b h hu)
        (fun f hf => hStep f (List.mem_cons_of_mem _ hf))

/-- Connectivity extends a vertex-set constraint preserved by every
adjacency in a selected circuit, starting from any circuit vertex. -/
theorem CircuitOn.vertices_subset_of_adj_closed
    {C : Finset E} {X Y : Finset V} (hC : G.CircuitOn C X) {v : V}
    (hvX : v ∈ X) (hvY : v ∈ Y)
    (hStep : ∀ {u w : V}, u ∈ Y → (G.underlyingOn (↑C : Set E)).Adj u w → w ∈ Y) :
    X ⊆ Y := by
  intro z hz
  let H := G.underlyingOn (↑C : Set E)
  let emb : H.induce (↑X : Set V) →g H := { toFun := Subtype.val, map_rel' := id }
  have hConn : (H.induce (↑X : Set V)).Connected := hC.connected
  obtain ⟨p⟩ := hConn.preconnected ⟨v,hvX⟩ ⟨z,hz⟩
  have hProp {u w : V} (q : H.Walk u w) : u ∈ Y → w ∈ Y := by
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun hY => ih (hStep hY h)
  exact hProp (p.map emb) hvY

/-- If all cubic vertices on one original circuit are removed and at
least one vertex on the other is removed, the remaining support is
balanced, in the structural setup of Claim 5. -/
theorem MinimalBadWatering.balanced_outside_of_claim_five_cover
    {A C D : Finset E} {X Y W : Finset V} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hDUn : ¬ G.BalancedOn D) (hXY : Disjoint X Y)
    (hNoThetaX : ¬ G.UnbalancedThetaOn (G.outsideSupport A X))
    (hCover : ∀ v, G.subgraphDegree A v = 3 → v ∈ X ∪ Y)
    (hRemove : ∀ v ∈ X, G.subgraphDegree A v = 3 → v ∈ W)
    (hMeet : ∃ y ∈ Y, y ∈ W) :
    G.BalancedOn (G.outsideSupport A W) := by
  classical
  by_contra hNot
  obtain ⟨B,Z,hBW,hB,_⟩ := G.exists_unbalanced_circuitOn (G.outsideSupport A W) hNot
  have hBA := hBW.trans (G.outsideSupport_subset A W)
  have hDis := Finset.disjoint_left.mp (hB.disjoint_of_subset_outsideSupport G hBW)
  obtain ⟨y₀,hy₀Y,hy₀W⟩ := hMeet
  have hNoExtra {e : E} (he : e ∈ B) (i : Bool) (hi : G.vertex e i ∈ Y) : e ∈ D := by
    by_contra heD
    let z := G.vertex e i
    have hz3 := G.subgraphDegree_eq_three_of_extra_incidence hDA (hBA he) heD i
      (hD.degree _ hi) (h.shrubbery.subcubic _)
    obtain ⟨x,hxX,hx3,⟨L⟩⟩ := G.exists_circuitLink_from_cubic
      hDA hCA hD hC hDUn hNoThetaX hXY.symm hi hz3 h.shrubbery.subcubic
      (fun _ => h.loopless) h.bridgelessOn
    have hzZ : z ∈ Z := by
      have hE := (G.mem_edgesInside.mp (hB.inside he)).2
      cases i
      · exact hE.1
      · exact hE.2
    have hxZ : x ∈ Z := by
      apply G.actual_walk_end_mem_of_step L.walk (fun v => v ∈ Z) hzZ
      intro f hf b hEnd hAt
      have hfData := L.edges_mem f hf
      have hF : f ∈ B := by
        by_cases hStart : G.vertex f b = z
        · have hEq := G.other_incidence_unique hDA (hD.degree z hi) (h.shrubbery.subcubic z)
            (hBA he) hfData.1 heD hfData.2.1 (rfl : G.vertex e i = z) hStart
          have hEq' : e = f := congrArg Prod.fst hEq
          exact hEq' ▸ he
        · have hInt := L.walk.end_mem_vertices_of_edge hf b
          have hDeg : G.subgraphDegree A (G.vertex f b) ≤ 2 := by
            have hN : G.subgraphDegree A (G.vertex f b) ≠ 3 := by
              intro h3
              rcases Finset.mem_union.mp (hCover _ h3) with hX | hY
              · exact hEnd (L.meet_right _ hInt hX)
              · exact hStart (L.meet_left _ hInt hY)
            have hHi := h.shrubbery.subcubic (G.vertex f b)
            omega
          have hEq : G.subgraphDegree B (G.vertex f b) =
              G.subgraphDegree A (G.vertex f b) := by
            have hm := G.subgraphDegree_mono hBA (G.vertex f b)
            rw [hB.degree _ hAt] at *
            omega
          exact G.endpoint_mem_of_same_subgraphDegree hBA hfData.1 b hEq
      have hEnds := (G.mem_edgesInside.mp (hB.inside hF)).2
      cases b
      · exact hEnds.2
      · exact hEnds.1
    exact hDis (hRemove x hxX hx3) hxZ
  by_cases hZY : ∃ z ∈ Z, z ∈ Y
  · obtain ⟨z,hzZ,hzY⟩ := hZY
    have hSub : Z ⊆ Y := hB.vertices_subset_of_adj_closed G hzZ hzY (by
      intro u v hu hv
      obtain ⟨_,e,he,i,h₀,h₁⟩ := hv
      have hE := hNoExtra he i (h₀.symm ▸ hu)
      have hEnds := (G.mem_edgesInside.mp (hD.inside hE)).2
      cases i
      · exact h₁ ▸ hEnds.2
      · exact h₁ ▸ hEnds.1)
    have hBD : B ⊆ D := fun e he =>
      hNoExtra he false (hSub (G.mem_edgesInside.mp (hB.inside he)).2.1)
    have hEq := (hB.eq_of_subset_circuit G hD hBD).2
    exact hDis hy₀W (hEq.symm ▸ hy₀Y)
  · have hDeg (v : V) (hv : v ∈ Z) : G.subgraphDegree A v ≤ 2 := by
      have hMax := h.shrubbery.subcubic v
      have hNe : G.subgraphDegree A v ≠ 3 := by
        intro h3
        rcases Finset.mem_union.mp (hCover v h3) with hx | hy
        · exact hDis (hRemove v hx h3) hv
        · exact hZY ⟨v,hv,hy⟩
      omega
    have hEq := hB.vertices_eq_of_degree_le_two_connected G hBA
      (hB.vertices_subset_wateringVertices G hBA) h.connected_active hDeg
    exact hDis hy₀W (hEq.symm ▸ hD.vertices_subset_wateringVertices G hDA hy₀Y)

end Flow8.SignedGraph
