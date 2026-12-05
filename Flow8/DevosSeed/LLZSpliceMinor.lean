import Flow8.DevosSeed.LLZSpliceTransport
import Flow8.DevosSeed.LLZSpliceConnectivity
import Flow8.DevosSeed.LLZSpliceDegree

/-! Package a local splice as a new valid partial ordered minor.
Alternation is recovered from non-linkage, not assumed for the new
positions, and the full original-edge contraction is retained. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk

variable {V E W J : Type*} {G : SignedGraph V E}

theorem vertexDisjointTwoLinks_reindex [Fintype E] [Fintype J]
    (v : V ≃ W) (e : E ≃ J) {k : ℕ} {T : PairTerminals V k}
    (h : HasVertexDisjointTwoLinks G Finset.univ T) :
    HasVertexDisjointTwoLinks (G.reindex v e) Finset.univ (v ∘ T) := by
  obtain ⟨i,j,hij,p,q,_,_,hDis⟩ := h
  have hCompat (a : E) (b : Bool) : (G.reindex v e).vertex (e a) b = v (G.vertex a b) := by
    simp [SignedGraph.reindex]
  obtain ⟨p',_,hp'⟩ := p.exists_map_vertices_edges v e hCompat
  obtain ⟨q',_,hq'⟩ := q.exists_map_vertices_edges v e hCompat
  refine ⟨i,j,hij,p',q',fun _ _ => Finset.mem_univ _,fun _ _ => Finset.mem_univ _,?_⟩
  intro a ha hb
  obtain ⟨z,hz,he⟩ := List.mem_map.mp (hp' ▸ ha)
  obtain ⟨w,hw,he'⟩ := List.mem_map.mp (hq' ▸ hb)
  have heq := v.injective (he.trans he'.symm)
  exact hDis z hz (heq.symm ▸ hw)

private theorem reachable_boundary_position_cast {H Q : SignedGraph V E} {k : ℕ}
    {T : PairTerminals V k} (eq : H = Q) (B : OrderedBoundary H T) (z : V) :
    (∃ i, (eq ▸ B : OrderedBoundary Q T).vertexAt i = z) ↔
      ∃ i, B.vertexAt i = z := by
  cases eq
  rfl

namespace PartialPairMinor

variable [Fintype V] [DecidableEq V] [DecidableEq E]
variable {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable (M : PartialPairMinor G A T) (hB : 2 ≤ M.boundary.length)
variable {U : Type*} [Fintype U] [DecidableEq U]

abbrev spliceOrigin := M.boundary.vertexAt (M.boundary.origin (by omega : 0 < M.boundary.length))

noncomputable abbrev spliceFiber := G.fiberGraph M.contraction (M.spliceOrigin hB)

noncomputable abbrev spliceLocalGraph (label : OwnerFiber M.owner (M.spliceOrigin hB) → U)
    (D : Finset (↥(G.fiberEdges M.contraction (M.spliceOrigin hB)))) :=
  quotientBy (M.spliceFiber hB) label D

noncomputable abbrev splicedGraph (label : OwnerFiber M.owner (M.spliceOrigin hB) → U)
    (D : Finset (↥(G.fiberEdges M.contraction (M.spliceOrigin hB)))) :=
  M.H.spliceVertex (M.spliceLocalGraph hB label D) (M.spliceOrigin hB)
    (refinementHinge (G := G) (M.spliceOrigin hB) label)

/-- A successful splice remembers the precise owner, degree, and
perimeter transfer, for the induction's maximal-score comparison. -/
structure SpliceResult (label : OwnerFiber M.owner (M.spliceOrigin hB) → U)
    (D : Finset (↥(G.fiberEdges M.contraction (M.spliceOrigin hB))))
    {q : ℕ} {S : PairTerminals U q}
    (C : OrderedBoundary (M.spliceLocalGraph hB label D) S) (b : Fin C.length) where
  minor : PartialPairMinor G A T
  renumber : RefinedVertices (M.spliceOrigin hB) U ≃ Fin minor.vertexCount
  owner_eq : minor.owner = renumber ∘ refinedOwner label
  degree_eq : ∀ z, minor.H.degree (renumber z) = (M.splicedGraph hB label D).degree z
  has_perimeter : ∀ i, ∃ j,
    minor.boundary.vertexAt j = renumber (M.boundary.spliceVertexAt C (by omega) b i)

variable (label : OwnerFiber M.owner (M.spliceOrigin hB) → U)
variable (D : Finset (↥(G.fiberEdges M.contraction (M.spliceOrigin hB))))

/-- Build the legitimate refined partial minor after supplying its
local ribbon, hinge incidences, and preserved old terminal marks. -/
noncomputable def buildSplice
    (labelOnto : Function.Surjective label)
    (hLoc : (M.spliceFiber hB).SupportContraction Finset.univ label D)
    {q : ℕ} {S : PairTerminals U q}
    (C : OrderedBoundary (M.spliceLocalGraph hB label D) S) (b : Fin C.length)
    (hb : 0 < b.val)
    (exitHinge : ∀ (s : Bool)
      (hs : M.H.vertex (M.boundary.edgeAt (M.boundary.origin (by omega))) s = M.spliceOrigin hB),
      refinementHinge (G := G) (M.spliceOrigin hB) label _ s hs = C.vertexAt b)
    (entryHinge : ∀ (s : Bool)
      (hs : M.H.vertex (M.boundary.edgeAt (prev (M.boundary.origin (by omega)))) s = M.spliceOrigin hB),
      refinementHinge (G := G) (M.spliceOrigin hB) label _ s hs = C.vertexAt (C.origin (by have := b.isLt; omega)))
    (hDetour : ∀ e ∈ M.boundary.fullDetourSet, ∀ s (hs : M.H.vertex e s = M.spliceOrigin hB),
      C.prefixDetourLabel b (refinementHinge (G := G) (M.spliceOrigin hB) label e s hs) = none)
    (hTwo : Linkage.TwoConnected (M.splicedGraph hB label D).underlying)
    (hD : ∀ z, (M.splicedGraph hB label D).degree z ≤ 3)
    (hTD : ∀ a, (M.splicedGraph hB label D).degree (refinedOwner label (initialPairs T a)) = 2)
    (hUD : ∀ z, (∀ a, refinedOwner label (T a) ≠ z) → (M.splicedGraph hB label D).degree z = 3)
    (positions : Fin m × Bool → Fin (b.val + M.boundary.length))
    (hPos : Function.Injective positions)
    (hMark : ∀ a, M.boundary.spliceVertexAt C (by omega) b (positions a) =
      refinedOwner label (initialPairs T a))
    (hNo : ¬ HasWeakTwoLinks G A T) :
    M.SpliceResult hB label D C b := by
  classical
  let B := M.boundary
  have hB₀ : 0 < B.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hB
  have hC₀ : 0 < C.length := Nat.zero_lt_of_lt b.isLt
  let x := M.spliceOrigin hB
  let G₀ := M.splicedGraph hB label D
  let R₀ := M.retained ∪ SupportContraction.flattenRetained D
  let owner₀ := refinedOwner label
  let H₀ := quotientBy G owner₀ R₀
  let e := refinementEdgeEquiv M.contraction x D
  let r := Fintype.equivFin (RefinedVertices x U)
  let H₁ := quotientBy G (r ∘ owner₀) R₀
  have hRC : G.SupportContraction A owner₀ R₀ :=
    M.contraction.refineFiber (FiberRefinement.ofSupportContraction M.contraction x hLoc)
  have hCN : G.SupportContraction A (r ∘ owner₀) R₀ := by
    exact ⟨hRC.retained_subset,fun e he hn => congrArg r (hRC.deletedInternal e he hn),
      fun u v huv => hRC.connectedFiber u v (r.injective huv)⟩
  have hEq : G₀.reindex r e = H₁ := G.refinement_reindex M.contraction x label D r
  have hEq₀ : G₀.reindex (Equiv.refl _) e = H₀ :=
    G.refinement_reindex M.contraction x label D (Equiv.refl _)
  have hinj : Function.Injective (owner₀ ∘ initialPairs T) := by
    intro a b he
    exact hPos ((B.spliceVertexAt_injective C hB₀ _) ((hMark a).trans (he.trans (hMark b).symm)))
  have hNo' : ¬ HasWeakTwoLinks G₀ Finset.univ (owner₀ ∘ initialPairs T) := by
    intro hl
    have hV := vertexDisjointTwoLinks_of_weakLinks G₀ hinj
      (fun z => by rw [G₀.subgraphDegree_univ_structure]; exact hD z)
      (fun a => by rw [G₀.subgraphDegree_univ_structure]; exact (hTD a).le) hl
    have hV' := vertexDisjointTwoLinks_reindex (Equiv.refl _) e hV
    rw [hEq₀] at hV'
    exact no_initial_weakLinks G hNo
      (SupportContraction.weakLinks_of_vertexDisjointTwoLinks G hRC hV')
  let B₀ : OrderedBoundary G₀ (owner₀ ∘ initialPairs T) := {
    length := b.val + B.length
    vertexAt := B.spliceVertexAt C hB₀ b
    edgeAt := B.spliceEdgeAt C b
    vertexDistinct := B.spliceVertexAt_injective C hB₀ b
    edgeDistinct := B.spliceEdgeAt_injective C b
    step := B.splice_step C hB hC₀ b _ exitHinge entryHinge
    position := positions
    positionDistinct := hPos
    terminalAt := hMark
    alternate := by
      apply alternating_of_common_circle_no_weakLinks G₀ Finset.univ
        (B.spliceVertexAt C hB₀ b) (B.spliceEdgeAt C b) positions
        (B.spliceEdgeAt_injective C b) hPos (fun _ => Finset.mem_univ _)
        (B.splice_step C hB hC₀ b _ exitHinge entryHinge)
      have hE : B.spliceVertexAt C hB₀ b ∘ positions = owner₀ ∘ initialPairs T := funext hMark
      rwa [hE]
    nonInterlacing := B.splice_nonInterlacing C hB₀ b hb _ hDetour
  }
  let B₁ : OrderedBoundary H₁ ((r ∘ owner₀) ∘ initialPairs T) :=
    hEq ▸ B₀.reindex r e
  let N : PartialPairMinor G A T := {
    vertexCount := Fintype.card (RefinedVertices x U)
    owner := r ∘ owner₀
    ownerOnto := r.surjective.comp (refinedOwner_onto label M.ownerOnto labelOnto)
    retained := R₀
    contraction := hCN
    twoConnected := by
      change Linkage.TwoConnected H₁.underlying
      rw [← hEq]
      exact G₀.twoConnected_reindex r e hTwo
    initialDegree := by
      intro a
      change H₁.degree (r (owner₀ (initialPairs T a))) = 2
      rw [← hEq,G₀.degree_reindex r e]
      exact hTD a
    subcubic := by
      intro z
      obtain ⟨u,rfl⟩ := r.surjective z
      change H₁.degree (r u) ≤ 3
      rw [← hEq,G₀.degree_reindex r e]
      exact hD u
    unmarkedDegree := by
      intro z hU
      obtain ⟨u,rfl⟩ := r.surjective z
      change H₁.degree (r u) = 3
      rw [← hEq,G₀.degree_reindex r e]
      exact hUD u (fun a hu => hU a (congrArg r hu))
    boundary := B₁
  }
  refine ⟨N,r,rfl,?_,?_⟩
  · intro z
    change H₁.degree (r z) = G₀.degree z
    rw [← hEq,G₀.degree_reindex r e]
  · intro i
    change ∃ j, B₁.vertexAt j = r (B.spliceVertexAt C hB₀ b i)
    exact (reachable_boundary_position_cast hEq (B₀.reindex r e) _).mpr ⟨i,rfl⟩

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction
