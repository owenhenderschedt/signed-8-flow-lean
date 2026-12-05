import Flow8.DevosSeed.STGraph
import Flow8.DevosSeed.STSphereRegions
import Flow8.DevosSeed.ConcretePath

/-! Walks in a concrete signed support transfer to its topological drawing
with the same vertex and edge order. If a graph edge has an alternate
walk, its drawn edge cannot border a spherical region on both sides. -/

namespace Flow8.SignedGraph

open Set GraphMinor Graph GraphMinor.Surface GraphMinor.GM11 Topology unitInterval

variable {V E S : Type*} [TopologicalSpace S] (G : SignedGraph V E)
variable {A : Finset E} (Γ : GraphDrawing (G.graphMinorOn A) S)

/-- The point representing an original vertex. -/
def drawPoint (v : V) : S :=
  (Γ.iso.vertexEquiv ⟨v,Set.mem_univ _⟩).val

theorem drawPoint_mem (v : V) : G.drawPoint Γ v ∈ Γ.drawing.V :=
  (Γ.iso.vertexEquiv ⟨v,Set.mem_univ _⟩).property

theorem drawPoint_injective : Function.Injective (G.drawPoint Γ) := by
  intro v u h
  exact congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext h))

theorem exists_drawPoint_eq {x : S} (hx : x ∈ Γ.drawing.V) :
    ∃ v, G.drawPoint Γ v = x := by
  let v := Γ.iso.vertexEquiv.symm ⟨x,hx⟩
  exact ⟨v.val,congrArg Subtype.val (Γ.iso.vertexEquiv.apply_symm_apply ⟨x,hx⟩)⟩

/-- The open arc representing an original edge, with default the empty
set for edges outside the support. -/
noncomputable def drawEdge (e : E) : Set S := by
  classical
  exact if h : e ∈ A then (Γ.iso.edgeEquiv ⟨e,h⟩).val else ∅

theorem drawEdge_eq {e : E} (he : e ∈ A) :
    G.drawEdge Γ e = (Γ.iso.edgeEquiv ⟨e,he⟩).val := by
  classical
  simp [drawEdge,he]

theorem drawEdge_mem {e : E} (he : e ∈ A) : G.drawEdge Γ e ∈ Γ.drawing.E := by
  rw [G.drawEdge_eq Γ he]
  exact (Γ.iso.edgeEquiv ⟨e,he⟩).property

theorem drawEdge_injOn : Set.InjOn (G.drawEdge Γ) (↑A : Set E) := by
  intro e he f hf h
  rw [G.drawEdge_eq Γ he,G.drawEdge_eq Γ hf] at h
  exact congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext h))

theorem exists_drawEdge_eq {a : Set S} (ha : a ∈ Γ.drawing.E) :
    ∃ e ∈ A, G.drawEdge Γ e = a := by
  let e := Γ.iso.edgeEquiv.symm ⟨a,ha⟩
  refine ⟨e.val,e.property,?_⟩
  rw [G.drawEdge_eq Γ e.property]
  exact congrArg Subtype.val (Γ.iso.edgeEquiv.apply_symm_apply ⟨a,ha⟩)

theorem drawEdge_isLink {e : E} (he : e ∈ A) (b : Bool) :
    Γ.drawing.toGraph.IsLink (G.drawEdge Γ e)
      (G.drawPoint Γ (G.vertex e b)) (G.drawPoint Γ (G.vertex e (!b))) := by
  rw [G.drawEdge_eq Γ he]
  exact (Γ.iso.isLink_iff ⟨e,he⟩ ⟨_,Set.mem_univ _⟩ ⟨_,Set.mem_univ _⟩).mp
    (G.graphMinorOn_isLink.mpr ⟨he,b,rfl,rfl⟩)

open Flow8.Remaining.Data.Walk in
/-- Transfer a concrete edge walk into a spanning subdrawing. -/
noncomputable def drawWalkIn [T2Space S] {D : Drawing S}
    (hD : D.IsSubdrawing Γ.drawing) (hV : D.V = Γ.drawing.V) :
    ∀ {u v : V} (p : G.ActualWalk u v)
      (_hp : ∀ e ∈ p.edges, e ∈ A ∧ G.drawEdge Γ e ∈ D.E),
    GraphWalk D.toGraph (G.drawPoint Γ u) (G.drawPoint Γ v)
  | _, _, .nil u, _ => .nil (by
    change G.drawPoint Γ u ∈ D.V
    rw [hV]
    exact G.drawPoint_mem Γ u)
  | _, _, .cons e b p, hp =>
    .cons
      ((hD.isLink_iff (hp e (by simp [edges])).2).mpr
         (G.drawEdge_isLink Γ (hp e (by simp [edges])).1 b))
      (drawWalkIn hD hV p (fun f hf => hp f (List.mem_cons_of_mem _ hf)))

open Flow8.Remaining.Data.Walk in
theorem drawWalkIn_edges [T2Space S] {D : Drawing S} (hD : D.IsSubdrawing Γ.drawing)
    (hV : D.V = Γ.drawing.V) {u v : V} (p : G.ActualWalk u v)
    (hp : ∀ e ∈ p.edges, e ∈ A ∧ G.drawEdge Γ e ∈ D.E) :
    (G.drawWalkIn Γ hD hV p hp).edges = p.edges.map (G.drawEdge Γ) := by
  induction p with
  | nil => rfl
  | cons e b p ih => simp [drawWalkIn,edges,ih]

open Flow8.Remaining.Data.Walk in
theorem drawWalkIn_support [T2Space S] {D : Drawing S} (hD : D.IsSubdrawing Γ.drawing)
    (hV : D.V = Γ.drawing.V) {u v : V} (p : G.ActualWalk u v)
    (hp : ∀ e ∈ p.edges, e ∈ A ∧ G.drawEdge Γ e ∈ D.E) :
    (G.drawWalkIn Γ hD hV p hp).support = p.vertices.map (G.drawPoint Γ) := by
  induction p with
  | nil => rfl
  | cons e b p ih => simp [drawWalkIn,vertices,ih]

/-- Transfer a concrete walk in the original edge support. -/
noncomputable def drawWalk [T2Space S] {u v : V} (p : G.ActualWalk u v)
    (hp : ∀ e ∈ p.edges, e ∈ A) :
    GraphWalk Γ.drawing.toGraph (G.drawPoint Γ u) (G.drawPoint Γ v) :=
  G.drawWalkIn Γ ⟨Subset.rfl,Subset.rfl⟩ rfl p
    (fun e he => ⟨hp e he,G.drawEdge_mem Γ (hp e he)⟩)

@[simp] theorem drawWalk_edges [T2Space S] {u v : V} (p : G.ActualWalk u v)
    (hp : ∀ e ∈ p.edges, e ∈ A) :
    (G.drawWalk Γ p hp).edges = p.edges.map (G.drawEdge Γ) :=
  G.drawWalkIn_edges Γ _ _ p _

@[simp] theorem drawWalk_support [T2Space S] {u v : V} (p : G.ActualWalk u v)
    (hp : ∀ e ∈ p.edges, e ∈ A) :
    (G.drawWalk Γ p hp).support = p.vertices.map (G.drawPoint Γ) :=
  G.drawWalkIn_support Γ _ _ p _

theorem draw_graphConnected [T2Space S]
    (h : (G.underlyingOn (↑A : Set E)).Connected) : GM06.IsGraphConnected Γ.drawing.toGraph := by
  refine ⟨?_,?_⟩
  · obtain ⟨v⟩ := h.nonempty
    exact ⟨G.drawPoint Γ v,G.drawPoint_mem Γ v⟩
  · intro u hu v hv
    obtain ⟨x,rfl⟩ := G.exists_drawPoint_eq Γ hu
    obtain ⟨y,rfl⟩ := G.exists_drawPoint_eq Γ hv
    obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable A (h.preconnected x y)
    exact ⟨G.drawWalk Γ p hp⟩

theorem draw_twoCell_of_connected_sphere [T2Space S]
    (hSphere : IsSphere S) (h : (G.underlyingOn (↑A : Set E)).Connected) : Γ.drawing.IsTwoCell :=
  DevosSeed.ST.drawing_twoCell_of_graph_connected_sphere hSphere (G.draw_graphConnected Γ h)

theorem draw_alternate_graphWalk [T2Space S] [DecidableEq E] {e : E} (he : e ∈ A)
    (h : (G.underlyingOn (↑(A.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true)) :
    Nonempty (GraphWalk (Γ.drawing.deleteEdge (G.drawEdge Γ e)).toGraph
      (G.drawPoint Γ (G.vertex e false)) (G.drawPoint Γ (G.vertex e true))) := by
  obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable (A.erase e) h
  let D := Γ.drawing.deleteEdge (G.drawEdge Γ e)
  refine ⟨G.drawWalkIn Γ (deleteEdge_isSubdrawing Γ.drawing _) (deleteEdge_V Γ.drawing _) p ?_⟩
  intro f hf
  obtain ⟨hne,hfA⟩ := Finset.mem_erase.mp (hp f hf)
  refine ⟨hfA,?_⟩
  change G.drawEdge Γ f ∈ D.E
  rw [deleteEdge_E]
  exact ⟨G.drawEdge_mem Γ hfA,
    fun hm => hne (G.drawEdge_injOn Γ hfA he (mem_singleton_iff.mp hm))⟩

/-- The ends of a parameterized drawn edge are the two original
ends, in one order or the other. -/
theorem draw_ends [T2Space S] {γ : Set S → I → S} (hγ : EdgePar Γ.drawing γ)
    {e : E} (he : e ∈ A) :
    (γ (G.drawEdge Γ e) (endOf false) = G.drawPoint Γ (G.vertex e false) ∧
      γ (G.drawEdge Γ e) (endOf true) = G.drawPoint Γ (G.vertex e true)) ∨
    (γ (G.drawEdge Γ e) (endOf false) = G.drawPoint Γ (G.vertex e true) ∧
      γ (G.drawEdge Γ e) (endOf true) = G.drawPoint Γ (G.vertex e false)) := by
  apply pair_eq_pair_iff.mp
  exact (closure_inter_V_eq hγ (G.drawEdge_mem Γ he)).symm.trans
    (G.drawEdge_isLink Γ he false).2.2.2

theorem draw_not_isTwoSided_of_reachable [T2Space S] [DecidableEq E]
    (hSphere : IsSphere S) {γ : Set S → I → S} (hγ : EdgePar Γ.drawing γ)
    {e : E} (he : e ∈ A)
    (h : (G.underlyingOn (↑(A.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true))
    {r : Set S} (hr : r ∈ Γ.drawing.R) :
    ¬ IsTwoSided r (G.drawEdge Γ e) := by
  apply DevosSeed.ST.not_isTwoSided_of_alternate_graphWalk_sphere hSphere hγ (G.drawEdge_mem Γ he) hr
  obtain ⟨p⟩ := G.draw_alternate_graphWalk Γ he h
  rcases G.draw_ends Γ hγ he with ⟨hF,hT⟩ | ⟨hF,hT⟩
  · rw [hF,hT]
    exact ⟨p⟩
  · rw [hF,hT]
    exact ⟨p.reverse⟩

end Flow8.SignedGraph
