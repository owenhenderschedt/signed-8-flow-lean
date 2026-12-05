import Flow8.DevosSeed.ClaimNineAvoidRim
import Flow8.DevosSeed.ClaimNineTrace

/-! Retain only the avoided quotient certificate and expand its fibres.
The resulting theta lies outside the excluded original fibre. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem lift_avoidingCircuitCertificate
    {A B F : Finset E} (hA : B ∪ F ⊆ A) (hBF : Disjoint B F)
    (hBBr : G.BridgelessOn B) (hBP : ∀ e ∈ B, ¬ G.negative e)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    {z : G.supportComponent B} {D : Finset ↥F}
    (C : (G.supportQuotient B F).AvoidingCircuitCertificate D z) :
    G.UnbalancedThetaOn (G.outsideSupport A (G.supportFibre B z)) := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  let Q := G.supportQuotient B F
  let L := traceSupport C.inner_edges
  let U := traceSupport C.edges
  let S := G.fibreUnion B C.verts
  have hOut : G.edgesInside B S ∪ U ⊆ G.outsideSupport A (G.supportFibre B z) := by
    intro e he
    have hn (v : V) (hv : v ∈ S) : v ∉ G.supportFibre B z := by
      intro h
      have h' := G.mem_fibreUnion.mp hv
      rw [G.mem_supportFibre.mp h] at h'
      exact C.avoids h'
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨hB,h₀,h₁⟩ := G.mem_edgesInside.mp h
      exact Finset.mem_filter.mpr ⟨hA (Finset.mem_union_left _ hB),hn _ h₀,hn _ h₁⟩
    · obtain ⟨f,hf,rfl⟩ := (mem_traceSupport _ _).mp h
      have hE := (Q.mem_edgesInside.mp (C.inside hf)).2
      exact Finset.mem_filter.mpr
        ⟨hA (Finset.mem_union_right _ f.property),hn _ (G.mem_fibreUnion.mpr hE.1),
          hn _ (G.mem_fibreUnion.mpr hE.2)⟩
  have hConn : (G.supportQuotient B U).ConnectedOn Finset.univ C.verts := by
    unfold ConnectedOn
    rw [G.underlyingOn_traceSupport_univ C.edges]
    exact C.connected
  have hUn : ¬ (G.supportQuotient B L).BalancedOn Finset.univ := by
    rintro ⟨s,hs,h⟩
    apply C.unbalanced
    refine ⟨s,hs,?_⟩
    intro e he
    let f : ↥L := ⟨e.val,(mem_traceSupport _ _).mpr ⟨e,he,rfl⟩⟩
    exact h f (Finset.mem_univ f)
  exact G.lift_unbalancedTheta_of_proper_circuit (hBF.mono_right (traceSupport_subset _)) hBBr hBP hOut
    (fun v => (G.subgraphDegree_mono (G.outsideSupport_subset _ _) v).trans (hMax v)) hConn
    (G.endpoint_inside_traceSupport C.inside) (G.bridgelessOn_traceSupport C.bridgeless)
    (traceSupport_ssubset C.proper) C.inner (G.circuitOn_traceSupport C.circuit) hUn

end Flow8.SignedGraph
