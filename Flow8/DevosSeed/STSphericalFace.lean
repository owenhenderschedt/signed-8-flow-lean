import Flow8.DevosSeed.STPlaneToSphere
import Flow8.DevosSeed.STSupportConnectivity
import Flow8.DevosSeed.STFaceTrail
import GraphMinor.GM09.DiscDrawing

/-! For a bridgeless loopless concrete support, a disc drawing with
marked boundary points gives a closed face trail through them on the
sphere. -/

namespace Flow8.SignedGraph

open GraphMinor Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM09
open Flow8.DevosSeed.ST Set Topology

variable {V E : Type*} [Finite V] (G : SignedGraph V E)

theorem exists_sphereFace_of_marked_planeDisc
    {A : Finset E} (Γ : GraphDrawing (G.graphMinorOn A) EuclideanPlane)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hΓD : Γ.drawing.U ⊆ D)
    {ι : Type*} (T : ι → V)
    (hMarks : ∀ i, graphDrawingVertexSet Γ (T i) ⊆ subBd D) :
    ∃ (Δ : GraphDrawing (G.graphMinorOn A) (OnePoint EuclideanPlane))
      (r : Set (OnePoint EuclideanPlane)),
      r ∈ Δ.drawing.R ∧ ∀ i, G.drawPoint Δ (T i) ∈ frontier r := by
  obtain ⟨Δ,r,hr,hExt⟩ := sphereDrawing_and_exterior_face_of_planeDisc Γ
    (G.graphMinorOn_vertexSet A ▸ Set.finite_univ)
    (G.graphMinorOn_edgeSet A ▸ A.finite_toSet)
    (G.graphMinorOn_noLoop hLoop) hD hΓD
  refine ⟨Δ,r,hr,?_⟩
  intro i
  apply hExt ⟨T i,Set.mem_univ _⟩
  rw [← subBd_eq_discBd_plane hD]
  exact hMarks i ⟨Set.mem_univ _,rfl⟩

/-- A marked, connected, bridgeless loopless support embedded in a disc
has a spherical face trail through all its marked vertices. -/
theorem exists_sphereFaceTrail_of_marked_planeDisc [DecidableEq E]
    {A : Finset E} (Γ : GraphDrawing (G.graphMinorOn A) EuclideanPlane)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected)
    (hA : A.Nonempty)
    (hBr : ∀ e ∈ A, (G.underlyingOn (↑(A.erase e) : Set E)).Reachable
      (G.vertex e false) (G.vertex e true))
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hΓD : Γ.drawing.U ⊆ D)
    {ι : Type*} (T : ι → V)
    (hMarks : ∀ i, graphDrawingVertexSet Γ (T i) ⊆ subBd D) :
    ∃ (Δ : GraphDrawing (G.graphMinorOn A) (OnePoint EuclideanPlane))
      (r : Set (OnePoint EuclideanPlane)),
      r ∈ Δ.drawing.R ∧ (∀ i, G.drawPoint Δ (T i) ∈ frontier r) ∧
        Nonempty (FaceTrail Δ.drawing r) := by
  obtain ⟨Δ,r,hr,hT⟩ := G.exists_sphereFace_of_marked_planeDisc Γ hLoop hD hΓD T hMarks
  have hSphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  obtain ⟨hS,hConnected⟩ := GM11.IsSphere.isClosedSurface hSphere
  let _ : ConnectedSpace (OnePoint EuclideanPlane) := hConnected
  obtain ⟨γ,hγ⟩ := exists_edgePar Δ.drawing
  obtain ⟨e,he⟩ := hA
  have hE : Δ.drawing.E.Nonempty := ⟨G.drawEdge Δ e,G.drawEdge_mem Δ he⟩
  have hSide : ∀ f ∈ Δ.drawing.E, ¬ IsTwoSided r f := by
    intro f hf
    obtain ⟨d,hd,rfl⟩ := G.exists_drawEdge_eq Δ hf
    exact G.draw_not_isTwoSided_of_reachable Δ hSphere hγ hd (hBr d hd) hr
  exact ⟨Δ,r,hr,hT,exists_faceTrail Δ.drawing r hS hSphere
    (G.draw_twoCell_of_connected_sphere Δ hSphere hConn) hE hr hSide⟩

end Flow8.SignedGraph
