import Flow8.DevosSeed.LLZSpliceBoundary
import Flow8.Reduction

/-! Relabel the edge sum and the finite vertex carrier of a splice
without changing its boundary, incidence degrees or connectivity. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.LinkageObstruction

variable {V E W J : Type*} (G : SignedGraph V E)

def reindexSupportHom (v : V ≃ W) (e : E ≃ J) (P : Set E) :
    G.underlyingOn P →g (G.reindex v e).underlyingOn {a | e.symm a ∈ P} where
  toFun := v
  map_rel' := by
    intro a b hab
    obtain ⟨hne,f,hf,d,ha,hb⟩ := hab
    refine ⟨fun h => hne (v.injective h),e f,by simpa using hf,d,?_,?_⟩
    · simpa [reindex] using congrArg v ha
    · simpa [reindex] using congrArg v hb

def reindexSupportHomBack (v : V ≃ W) (e : E ≃ J) (P : Set E) :
    (G.reindex v e).underlyingOn {a | e.symm a ∈ P} →g G.underlyingOn P where
  toFun := v.symm
  map_rel' := by
    intro a b hab
    obtain ⟨hne,f,hf,d,ha,hb⟩ := hab
    refine ⟨fun h => hne (v.symm.injective h),e.symm f,hf,d,?_,?_⟩
    · simpa [reindex] using congrArg v.symm ha
    · simpa [reindex] using congrArg v.symm hb

theorem reachable_reindex_iff (v : V ≃ W) (e : E ≃ J) (P : Set E) (a b : V) :
    ((G.reindex v e).underlyingOn {d | e.symm d ∈ P}).Reachable (v a) (v b) ↔
      (G.underlyingOn P).Reachable a b := by
  constructor
  · intro h
    have hR := h.map (G.reindexSupportHomBack v e P)
    change (G.underlyingOn P).Reachable (v.symm (v a)) (v.symm (v b)) at hR
    simpa using hR
  · exact fun h => h.map (G.reindexSupportHom v e P)

def reindexUnderlyingHom (v : V ≃ W) (e : E ≃ J) :
    G.underlying →g (G.reindex v e).underlying where
  toFun := v
  map_rel' := by
    intro a b hab
    obtain ⟨hne,f,d,ha,hb⟩ := hab
    refine ⟨fun h => hne (v.injective h),e f,d,?_,?_⟩
    · simpa [reindex] using congrArg v ha
    · simpa [reindex] using congrArg v hb

theorem twoConnected_reindex (v : V ≃ W) (e : E ≃ J)
    (h : Flow8.DevosSeed.Linkage.TwoConnected G.underlying) :
    Flow8.DevosSeed.Linkage.TwoConnected (G.reindex v e).underlying := by
  let f := G.reindexUnderlyingHom v e
  refine ⟨?_,?_,?_⟩
  · intro a b
    have h' := (h.connected (v.symm a) (v.symm b)).map f
    change (G.reindex v e).underlying.Reachable (v (v.symm a)) (v (v.symm b)) at h'
    simpa using h'
  · intro c a b ha hb
    obtain ⟨p,hp⟩ := h.avoidsOne (v.symm c) (v.symm a) (v.symm b)
      (fun h => ha (v.symm.injective h)) (fun h => hb (v.symm.injective h))
    have ha' : f (v.symm a) = a := v.apply_symm_apply a
    have hb' : f (v.symm b) = b := v.apply_symm_apply b
    let q := (p.map f).copy ha' hb'
    refine ⟨q,?_⟩
    intro hc
    have hc' : c ∈ p.support.map f := by simpa [q,SimpleGraph.Walk.support_map] using hc
    obtain ⟨w,hw,hEq⟩ := List.mem_map.mp hc'
    have hw' : w = v.symm c := v.injective (hEq.trans (v.apply_symm_apply c).symm)
    exact hp (hw' ▸ hw)
  · intro a b hab
    obtain ⟨c,ha,hb⟩ := h.third (v.symm a) (v.symm b) (fun h => hab (v.symm.injective h))
    exact ⟨v c,fun he => ha (v.injective (he.trans (v.apply_symm_apply a).symm)),
      fun he => hb (v.injective (he.trans (v.apply_symm_apply b).symm))⟩

section Refinement

variable {U K X : Type*} [DecidableEq W] [DecidableEq E]
variable {A R : Finset E} {owner : V → W}
variable (hc : G.SupportContraction A owner R) (x : W)

private theorem eq_of_vertex_outward {A B : SignedGraph X K}
    (hv : A.vertex = B.vertex) (ho : A.outward = B.outward) : A = B := by
  cases A
  cases B
  simp_all

theorem refinement_reindex
    (label : OwnerFiber owner x → U) (D : Finset (↥(G.fiberEdges hc x)))
    (v : RefinedVertices x U ≃ X) :
    ((quotientBy G owner R).spliceVertex (quotientBy (G.fiberGraph hc x) label D)
        x (refinementHinge (G := G) x label)).reindex v (refinementEdgeEquiv hc x D) =
      quotientBy G (v ∘ refinedOwner label) (R ∪ SupportContraction.flattenRetained D) := by
  let e := refinementEdgeEquiv hc x D
  let G₀ := (quotientBy G owner R).spliceVertex (quotientBy (G.fiberGraph hc x) label D)
        x (refinementHinge (G := G) x label)
  apply eq_of_vertex_outward
  · funext j d
    obtain ⟨f,rfl⟩ := e.surjective j
    change v (G₀.vertex (e.symm (e f)) d) =
      v ((quotientBy G (refinedOwner label) (R ∪ SupportContraction.flattenRetained D)).vertex (e f) d)
    rw [e.symm_apply_apply]
    exact congrArg v (G.refinement_vertex hc x label D f d).symm
  · funext j d
    obtain ⟨f,rfl⟩ := e.surjective j
    change G₀.outward (e.symm (e f)) d =
      (quotientBy G (refinedOwner label) (R ∪ SupportContraction.flattenRetained D)).outward (e f) d
    rw [e.symm_apply_apply]
    exact (G.refinement_outward hc x label D f d).symm

end Refinement
end Flow8.SignedGraph

namespace Flow8.DevosSeed.LinkageObstruction.OrderedBoundary

open Flow8.SignedGraph
open SimpleGraph

variable {V E W J : Type*} {G : SignedGraph V E} {k : ℕ} {T : PairTerminals V k}

/-- Relabel an entire boundary, including the connected components of
its nonperimeter edges. -/
def reindex (B : OrderedBoundary G T) (v : V ≃ W) (e : E ≃ J) :
    OrderedBoundary (G.reindex v e) (v ∘ T) where
  length := B.length
  vertexAt := v ∘ B.vertexAt
  edgeAt := e ∘ B.edgeAt
  vertexDistinct := v.injective.comp B.vertexDistinct
  edgeDistinct := e.injective.comp B.edgeDistinct
  step := by
    intro i
    obtain ⟨b,hs,ht⟩ := B.step i
    exact ⟨b,by simpa [SignedGraph.reindex,Function.comp_def] using congrArg v hs,
      by simpa [SignedGraph.reindex,Function.comp_def] using congrArg v ht⟩
  position := B.position
  positionDistinct := B.positionDistinct
  terminalAt := fun d => congrArg v (B.terminalAt d)
  alternate := B.alternate
  nonInterlacing := by
    let P : Set E := {f | ∀ j, B.edgeAt j ≠ f}
    let Q : Set J := {f | ∀ j, (e ∘ B.edgeAt) j ≠ f}
    have hQ : Q = {a | e.symm a ∈ P} := by
      ext f
      obtain ⟨g,rfl⟩ := e.surjective f
      change (∀ j, e (B.edgeAt j) ≠ e g) ↔ ∀ j, B.edgeAt j ≠ e.symm (e g)
      rw [e.symm_apply_apply]
      exact ⟨fun h j he => h j (congrArg e he),fun h j he => h j (e.injective he)⟩
    change Flow8.DevosSeed.CircleInterval.NonInterlacing (fun i =>
      ((G.reindex v e).underlyingOn Q).connectedComponentMk (v (B.vertexAt i)))
    rw [hQ]
    intro i j k l hij hjk hkl hik hjl
    have hEq (i j : Fin B.length) :
      ((G.reindex v e).underlyingOn {a | e.symm a ∈ P}).connectedComponentMk (v (B.vertexAt i)) =
        ((G.reindex v e).underlyingOn {a | e.symm a ∈ P}).connectedComponentMk (v (B.vertexAt j)) ↔
      (G.underlyingOn P).connectedComponentMk (B.vertexAt i) =
        (G.underlyingOn P).connectedComponentMk (B.vertexAt j) := by
      constructor
      · intro he
        exact ConnectedComponent.sound ((G.reachable_reindex_iff v e P _ _).mp (ConnectedComponent.exact he))
      · intro he
        exact ConnectedComponent.sound ((G.reachable_reindex_iff v e P _ _).mpr (ConnectedComponent.exact he))
    exact (hEq _ _).mpr (B.nonInterlacing _ _ _ _ hij hjk hkl ((hEq _ _).mp hik) ((hEq _ _).mp hjl))

end Flow8.DevosSeed.LinkageObstruction.OrderedBoundary
