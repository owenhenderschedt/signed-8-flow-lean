import Flow8.DevosSeed.LLZFinish
import Flow8.DevosSeed.LLZK2CubicComplete
import Flow8.DevosSeed.LLZFusedK2

namespace Flow8.DevosSeed.LinkageObstruction

universe u

/-- The ordered weak-linkage theorem on the subcubic loopless cores
needed by the balanced modular-flow proof. -/
theorem subcubicOrderedPairs : SubcubicOrderedPairs.{u} := by
  apply subcubicOrderedPairs_of_oneEdgeSplices degreeThreeK2Improves
  intro V E _ _ _ _ G A m T hLoop hMax hT hTD hNo M
  exact M.fusedK2_improves hTD hNo

end Flow8.DevosSeed.LinkageObstruction
