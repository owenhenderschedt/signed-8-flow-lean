import Flow8.DevosSeed.ClaimNineAvoidLift
import Flow8.DevosSeed.ClaimNineDegreeTwo

/-! A degree-two quotient vertex of the signed rim comes from a
singleton ambient degree-two fibre. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem singleton_supportFibre_of_degreeTwo_signedRim
    {A B F : Finset E} (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hA : B ∪ F = A) (hBF : Disjoint B F)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hBBr : G.BridgelessOn B) (hBP : ∀ e ∈ B, ¬ G.negative e)
    {k : ℕ} (hk : 2 ≤ k)
    (S : SignedRim (G.supportQuotient B F) Finset.univ k)
    (hQmax : ∀ v, (G.supportQuotient B F).subgraphDegree Finset.univ v ≤ 3)
    (z : G.supportComponent B) (hz : (G.supportQuotient B F).subgraphDegree Finset.univ z = 2) :
    ∃ v : V, G.supportFibre B z = {v} ∧ G.subgraphDegree A v = 2 := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  obtain ⟨C⟩ := S.avoid_degree_two hk hQmax hz
  have hTheta := G.lift_avoidingCircuitCertificate (le_of_eq hA) hBF hBBr hBP bad.shrubbery.subcubic C
  exact G.singleton_supportFibre_of_degree_two_of_theta_outside bad hA hF hBP hBBr z hz hTheta

end Flow8.SignedGraph
