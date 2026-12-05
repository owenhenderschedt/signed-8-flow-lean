import Flow8.DevosSeed.TwoPairReducedSimple
import Flow8.DevosSeed.LLZSpliceTransport
import Flow8.DevosSeed.ClaimSixFibres

/-! The finite quotient of the two-pair reduction becomes an ordered
minor by relabelling its carrier with a Fin type. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction Flow8.DevosSeed
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- A two-vertex-connected support is bridgeless. If an edge is not a
loop, split its detour at a third vertex and avoid the opposite
endpoint in each half. -/
theorem bridgelessOn_of_linkageTwoConnected {A : Finset E}
    (hTwo : Linkage.TwoConnected (G.underlyingOn (↑A : Set E))) : G.BridgelessOn A := by
  intro e he
  by_cases hEnds : G.vertex e false = G.vertex e true
  · rw [hEnds]
  obtain ⟨z,hz₀,hz₁⟩ := hTwo.third _ _ hEnds
  obtain ⟨p,hp⟩ := hTwo.avoidsOne (G.vertex e true) (G.vertex e false) z hEnds hz₁
  obtain ⟨q,hq⟩ := hTwo.avoidsOne (G.vertex e false) z (G.vertex e true) hz₀ (fun h => hEnds h.symm)
  obtain ⟨p',hpV,_,hpA⟩ := G.exists_lift_supported_walk A p
  obtain ⟨q',hqV,_,hqA⟩ := G.exists_lift_supported_walk A q
  apply G.reachable_of_actualWalk (A.erase e) (p'.append q')
  intro d hd
  rcases List.mem_append.mp (p'.edges_append q' ▸ hd) with h | h
  · refine Finset.mem_erase.mpr ⟨?_,hpA d h⟩
    rintro rfl
    exact hp (hpV ▸ p'.end_mem_vertices_of_edge h true)
  · refine Finset.mem_erase.mpr ⟨?_,hqA d h⟩
    rintro rfl
    exact hq (hqV ▸ q'.end_mem_vertices_of_edge h false)

/-- On a connected bridgeless support a vertex with another vertex
distinct from it has at least two incidences. -/
theorem subgraphDegree_ge_two_of_connected_bridgeless {A : Finset E}
    (hC : (G.underlyingOn (↑A : Set E)).Preconnected) (hBr : G.BridgelessOn A)
    {x y : V} (hne : x ≠ y) : 2 ≤ G.subgraphDegree A x := by
  obtain ⟨p⟩ := hC x y
  cases p with
  | nil => exact (hne rfl).elim
  | cons h _ =>
    obtain ⟨_,e,he,b,hx,_⟩ := h
    exact hx ▸ G.two_le_degree_of_incident_of_bridgelessOn hBr he b

/-- Keep all concrete edge identities and use a Fin carrier for a
reduced quotient with an ordered boundary and the correct degrees. -/
noncomputable def TwoPairCandidate.toOrderedPairMinor
    {A : Finset E} {k : ℕ} {T : PairTerminals V k} (M : G.TwoPairCandidate A T)
    (hOther : ∀ x, (∀ i, M.owner (T i) ≠ x) → (quotientBy G M.owner M.R).degree x = 3)
    (B : OrderedBoundary (quotientBy G M.owner M.R) (M.owner ∘ T)) : OrderedPairMinor G A T := by
  classical
  let e := Fintype.equivFin M.carrier
  let I := Equiv.refl ↥M.R
  let K := quotientBy G M.owner M.R
  have heq : K.reindex e I = quotientBy G (e ∘ M.owner) M.R := rfl
  refine {
    vertexCount := Fintype.card M.carrier
    owner := e ∘ M.owner
    ownerOnto := e.surjective.comp M.onto
    retained := M.R
    retainedSub := M.contraction.retained_subset
    deletedInternal := ?_
    connectedFiber := ?_
    twoConnected := ?_
    terminalDegree := ?_
    otherDegree := ?_
    boundary := heq ▸ B.reindex e I }
  · intro d hd hn
    exact congrArg e (M.contraction.deletedInternal d hd hn)
  · intro x y hxy
    exact M.contraction.connectedFiber x y (e.injective hxy)
  · rw [← heq]
    exact K.twoConnected_reindex e I M.two
  · intro i
    change (quotientBy G (e ∘ M.owner) M.R).degree (e (M.owner (T i))) = 2
    rw [← heq,K.degree_reindex]
    exact M.termDegree i
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← heq,K.degree_reindex]
    exact hOther x (fun i h => hy i (congrArg e h))

end Flow8.SignedGraph
