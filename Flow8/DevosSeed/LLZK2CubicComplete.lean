import Flow8.DevosSeed.LLZLastDegree
import Flow8.DevosSeed.LLZK2Splice

namespace Flow8.DevosSeed.LinkageObstruction

universe u

/-- The exceptional one-edge fibre at a degree-three last terminal. -/
theorem degreeThreeK2Improves : DegreeThreeK2Improves.{u} := by
  intro V E _ _ _ _ G A m T M d D hB hX h₃ hI hNo hLoop _ hTD hCard hDegree hSingle
  exact D.exists_better_of_localK2 hB hX h₃ hI hNo hLoop (hTD (Fin.last m,d)) hCard hDegree hSingle

end Flow8.DevosSeed.LinkageObstruction
