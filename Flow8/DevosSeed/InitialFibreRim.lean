import Flow8.DevosSeed.RimSupport

/-! The output of the ordered minor before restoring fibre bridges. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

structure InitialFibreRim (A B F : Finset E) (k : ℕ) where
  cover : B ∪ F = A
  disjoint : Disjoint B F
  proper_edges : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true)
  fibre_positive : ∀ e ∈ B, ¬ G.negative e
  quotient_subcubic : ∀ v, (G.supportQuotient B F).subgraphDegree Finset.univ v ≤ 3
  layout : SignedRim (G.supportQuotient B F) Finset.univ k
  nonInterlacing : layout.NonInterlacingAttachments

end Flow8.SignedGraph
