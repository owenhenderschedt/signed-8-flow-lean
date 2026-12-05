import Flow8.DevosSeed.ClaimTenRim
import Flow8.DevosSeed.SignedRimFinal

/-! The final Claim 9--11 contradiction after the normalized
quotient's noninterlacing order is supplied. -/

namespace Flow8.SignedGraph.PositiveFibreRim

open Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A B F : Finset E}
variable (M : G.PositiveFibreRim A B F 2)

theorem contradiction_of_one_subdivision_and_nonInterlacing
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {i j : Fin 2} (hij : i ≠ j)
    (hi : M.layout.subdivisionCount i = 0) (hj : M.layout.subdivisionCount j = 1)
    (hNo : NonInterlacing (fun t =>
      ((G.supportQuotient B F).underlyingOn (↑(Finset.univ \ (M.layout.rim.edgeSupport ∪
        ((M.layout.link i).edges.toFinset ∪ (M.layout.link j).edges.toFinset))) : Set ↥F)).connectedComponentMk
        (M.layout.rim.v t))) : False := by
  let S := M.ambientRim_of_one_subdivision bad hij hj
  exact S.no_small_subdivision_layout bad hij ((M.ambientRim_subdivisionCount bad hij hj i).trans hi)
    ((M.ambientRim_subdivisionCount bad hij hj j).trans hj)
    (fun _ hv => M.ambientRim_cubic_perimeter bad hij hj hv) (M.ambientRim_nonInterlacing bad hij hj hNo)

end Flow8.SignedGraph.PositiveFibreRim
