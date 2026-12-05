import Flow8.DevosSeed.ClaimThreeGeometry
import Flow8.DevosSeed.ClaimThreeTheta
import Flow8.DevosSeed.WateringClaimOneSize

/-! Claim 3 of the DeVos shrubbery argument. A two-edge balanced shore
against a cyclic balanced shore or against a theta has no cubic vertex. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E}

namespace MinimalBadWatering

/-- The two-shore configuration in Claim 3 has only ambient degree-two
vertices on the balanced shore. -/
theorem balanced_twoCut_degree_two
    {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    {S : Finset V} (hS : S ⊂ G.wateringVertices A)
    (hCut : (G.boundaryOn A S).card = 2)
    (hBal : G.BalancedOn (G.edgesInside A S))
    (hOut : G.UnbalancedThetaOn (G.outsideSupport A S) ∨
      (G.BalancedOn (G.outsideSupport A S) ∧
        ∃ T Y, T ⊆ G.outsideSupport A S ∧ G.CircuitOn T Y))
    {v : V} (hv : v ∈ S) : G.subgraphDegree A v = 2 := by
  by_contra hn
  have hMin := bad.active_min_degree_two (hS.le hv)
  have hMax := bad.shrubbery.subcubic v
  have hThree : G.subgraphDegree A v = 3 := by omega
  obtain ⟨C,X,_,hX,hC⟩ :=
    G.exists_removable_inside_balanced_twoCut_of_degreeThree bad.shrubbery
      bad.connected_active bad.bridgelessOn (fun _ he => bad.loopless he)
      hS hCut hBal hv hThree
  exact bad.no_removable_inside_two_cut G (active_inside (G := G) (A := A))
    bad.connected_active bad.bridgelessOn ⟨v,hv⟩ hS hCut hBal hOut hX hC

end MinimalBadWatering
end Flow8.SignedGraph
