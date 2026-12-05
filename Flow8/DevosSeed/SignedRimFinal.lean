import Flow8.DevosSeed.CrossedIndexedArcs
import Flow8.DevosSeed.AlternationAdjacent
import Flow8.DevosSeed.SignedRimShortLinks

/-! Apply Claims 10 and 11 and the final interval argument to the
original signed rim once its subdivision counts are zero and one. -/
namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Flow8.SignedGraph V E} {A : Finset E} (S : SignedRim G A 2)

private theorem opposite_endpoint_order {i j : Fin 2} (hij : i ≠ j) :
    ∃ t : Bool,
      InOpenCyclicArc (S.pos (i,false)) (S.pos (i,true)) (S.pos (j,t)) ∧
      ¬ InOpenCyclicArc (S.pos (i,false)) (S.pos (i,true)) (S.pos (j,!t)) := by
  classical
  let arc := InOpenCyclicArc (S.pos (i,false)) (S.pos (i,true))
  have hAlt : arc (S.pos (j,false)) ≠ arc (S.pos (j,true)) := S.alternate i j hij
  by_cases h : arc (S.pos (j,false))
  · exact ⟨false,h,fun ht => hAlt (propext ⟨fun _ => ht,fun _ => h⟩)⟩
  · have ht : arc (S.pos (j,true)) := by
      by_contra h'
      exact hAlt (propext ⟨fun hx => (h hx).elim,fun hx => (h' hx).elim⟩)
    exact ⟨true,ht,h⟩

theorem exists_crossed_core_and_ordered_attachments
    {i j : Fin 2} (hij : i ≠ j)
    (hi : S.subdivisionCount i = 0) (hj : S.subdivisionCount j = 1)
    (hNo : NonInterlacing (fun x =>
      (G.underlyingOn (↑(A \ (S.rim.edgeSupport ∪
        ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset))) : Set E)).connectedComponentMk
        (S.rim.v x))) :
    ∃ K : G.CrossedCore A, K.perimeterVertices = S.rim.vertexSupport ∧
      Nonempty K.OrderedAttachments := by
  classical
  obtain ⟨t,hBt,hOt⟩ := S.opposite_endpoint_order hij
  let start := S.pos (i,false)
  let R := rotateEquiv start
  let C := S.rim.rotate start
  let p := R.symm ∘ S.pos
  have hLin := rotated_linear_order S.pos S.pos_inj hij false t hBt hOt
  let P : FourRimPositions C.n :=
    ⟨p (i,false),p (j,t),p (i,true),p (j,!t),hLin.1,hLin.2.1,hLin.2.2⟩
  obtain ⟨F⟩ := C.exists_fourArcs P
  let corner (a : Fin 4) := C.v (P.index a)
  have hCorners : Function.Injective corner := C.inj_v.comp P.index_injective
  have h0 : corner 0 = S.terminal (i,false) :=
    S.rim.cast_rotated_vertices start (S.pos (i,false))
  have h1 : corner 1 = S.terminal (j,t) :=
    S.rim.cast_rotated_vertices start (S.pos (j,t))
  have h2 : corner 2 = S.terminal (i,true) :=
    S.rim.cast_rotated_vertices start (S.pos (i,true))
  have h3 : corner 3 = S.terminal (j,!t) :=
    S.rim.cast_rotated_vertices start (S.pos (j,!t))
  have hCE : C.edgeSupport = S.rim.edgeSupport := S.rim.rotate_edgeSupport start
  have hCV : C.vertexSupport = S.rim.vertexSupport := by
    ext v
    simp only [CircularFrame.vertexSupport,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨R x,hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨R.symm x,(S.rim.cast_rotated_vertices start x).trans hx⟩
  obtain ⟨cl,b,hCl,hclA,hclNeg,hcl₀,hcl₂⟩ := S.unsubdivided_data hi
  obtain ⟨y,hy,hyOut,hyDeg⟩ := S.one_subdivided_data hj
  obtain ⟨dn,hdn,hdnNeg,hdnUnique⟩ := S.link_negative j
  have hcl : cl ∈ (S.link i).edges := by simp [hCl]
  have hND : cl ≠ dn := fun h => S.link_disjoint i j hij hcl (h.symm ▸ hdn)
  have hLast : S.terminal (j,!(!t)) = corner 1 := by
    rw [Bool.not_not]
    exact h1.symm
  let diag := (S.orientLink j (!t)).cast h3.symm hLast
  have hDiagV : diag.vertices = [corner 3,y,corner 1] := by
    simp only [diag,Walk.vertices_cast]
    rw [S.orientLink_vertices_of_one_subdivision (!t) hy,Bool.not_not,h3,h1]
  have hDiagE (e : E) : e ∈ diag.edges ↔ e ∈ (S.link j).edges := by
    simp only [diag,Walk.edges_cast]
    exact S.orientLink_edges j (!t) e
  have hPair (f : Fin 2) : f = i ∨ f = j :=
    (by decide : ∀ i j f : Fin 2, i ≠ j → f = i ∨ f = j) i j f hij
  have hNeg (e : E) (he : e ∈ A) : G.negative e ↔ e = cl ∨ e = dn := by
    constructor
    · intro hn
      obtain ⟨f,hf⟩ := S.negative_covered e he hn
      rcases hPair f with rfl|rfl
      · exact Or.inl (by simpa only [hCl,List.mem_singleton] using hf)
      · exact Or.inr (hdnUnique e hf hn)
    · rintro (rfl|rfl) <;> assumption
  let K : G.CrossedCore A := {
    corner := corner
    corner_injective := hCorners
    arc := F.path
    arc_nodup := F.simple
    arc_positive := fun a e he => by
      have heC := (F.edge_covered e).mpr ⟨a,he⟩
      rw [hCE] at heC
      exact ⟨S.rim_in heC,S.rim_positive e heC⟩
    corner_on_arc := F.corner_on_arc
    different_arcs_meet_at_corner := F.arc_intersection_at_corner
    perimeterEdges := C.edgeSupport
    perimeterVertices := C.vertexSupport
    perimeter_circuit := C.circuit
    perimeter_subset := hCE.symm ▸ S.rim_in
    perimeter_eq_edges := F.edge_covered
    perimeter_eq_vertices := F.vertex_covered
    interior := y
    interior_outside := fun h => hyOut (hCV ▸ h)
    interior_degree_two := hyDeg
    close := cl
    close_bit := b
    close_in := hclA
    close_start := hcl₀.trans h0.symm
    close_end := hcl₂.trans h2.symm
    diagonal := diag
    diagonal_vertices := hDiagV
    diagonal_in := fun e he => S.link_in j e ((hDiagE e).mp he)
    second_negative := dn
    negatives_distinct := hND
    second_on_diagonal := (hDiagE dn).mpr hdn
    negatives := hNeg }
  have hAt : K.attachmentEdges = A \ (S.rim.edgeSupport ∪
      ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset)) := by
    change A \ (C.edgeSupport ∪ insert cl diag.edges.toFinset) = _
    have heDiag : diag.edges.toFinset = (S.link j).edges.toFinset := by
      ext e
      exact (List.mem_toFinset.trans ((hDiagE e).trans List.mem_toFinset.symm))
    rw [heDiag,hCE,hCl]
    simp [Finset.singleton_union]
  have hNIR : NonInterlacing (K.attachmentClass ∘ C.v) := by
    change NonInterlacing (fun x =>
      (G.underlyingOn (↑K.attachmentEdges : Set E)).connectedComponentMk (C.v x))
    rw [hAt]
    exact NonInterlacing.rotate hNo start
  let O : K.OrderedAttachments := Flow8.SignedGraph.CrossedCore.OrderedAttachments.ofCyclic K
    C.v C.e C.inj_v (fun v => by
      change v ∈ C.vertexSupport ↔ _
      simp [CircularFrame.vertexSupport])
    (fun e => by
      change e ∈ C.edgeSupport ↔ _
      simp [CircularFrame.edgeSupport])
    C.step P.index P.index_injective (fun _ => rfl) P.index_between P.index_opposite
    (fun a v h => (F.vertex_exact a v).mp h) hNIR
  exact ⟨K,hCV,⟨O⟩⟩

/-- The original, uncontracted last crossed layout contradicts minimality. -/
theorem no_small_subdivision_layout
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {i j : Fin 2} (hij : i ≠ j) (hi : S.subdivisionCount i = 0) (hj : S.subdivisionCount j = 1)
    (hPer : ∀ v ∈ S.rim.vertexSupport, G.subgraphDegree A v = 3)
    (hNo : NonInterlacing (fun x =>
      (G.underlyingOn (↑(A \ (S.rim.edgeSupport ∪
        ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset))) : Set E)).connectedComponentMk
        (S.rim.v x))) : False := by
  obtain ⟨K,hKV,⟨O⟩⟩ := S.exists_crossed_core_and_ordered_attachments hij hi hj hNo
  exact Flow8.SignedGraph.CrossedCore.OrderedAttachments.contradiction K O bad (fun v hv => hPer v (hKV ▸ hv))

end Flow8.DevosSeed.LinkageObstruction.SignedRim
