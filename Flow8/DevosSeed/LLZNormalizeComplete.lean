import Flow8.DevosSeed.LLZNormalize
import Flow8.DevosSeed.SubdivisionAttachments

/-! The positive ordered quotient can be normalized without a separate
minimal-contraction assumption. -/

namespace Flow8.SignedGraph.InitialFibreRim

open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {k : ℕ}

theorem subdivisionRimStep : SubdivisionRimStep G k := by
  intro B F e S D hD
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  letI : Fintype (G.supportComponent (B.erase e)) := Fintype.ofFinite _
  exact ⟨S.liftSignedRim D,S.nonInterlacingAttachments_liftSignedRim D hD⟩

/-- Expose all contracted fibre bridges, preserving the signed
subdivisions, their alternating rim order, and the attachment order. -/
theorem normalize {B F : Finset E} (M : G.InitialFibreRim A B F k)
    (hBr : G.BridgelessOn A) :
    ∃ B' F', ∃ N : G.PositiveFibreRim A B' F' k, N.layout.NonInterlacingAttachments :=
  M.normalize_of_step (bridgeRestoreStep_of_subdivision hBr subdivisionRimStep)

end Flow8.SignedGraph.InitialFibreRim
