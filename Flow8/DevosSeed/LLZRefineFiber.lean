import Flow8.DevosSeed.LLZContraction

/-! Expand one contracted vertex by a new local contraction inside
its original fiber. This is the operation used after applying the
two-pair theorem locally in LLZ Claims 6.4 and 6.6. -/

namespace Flow8.Remaining.Data.Walk

variable {V E W J : Type*} {ends : E → Bool → V} {target : J → Bool → W}

/-- Reindex a concrete walk along a vertex and edge map that respects
incidences; the edge and vertex lists are tracked exactly. -/
theorem exists_map_vertices_edges (fv : V → W) (fe : E → J)
    (hf : ∀ e b, target (fe e) b = fv (ends e b))
    {u v : V} (p : Walk ends u v) :
    ∃ q : Walk target (fv u) (fv v),
      q.edges = p.edges.map fe ∧ q.vertices = p.vertices.map fv := by
  induction p with
  | nil u => exact ⟨.nil (fv u),rfl,rfl⟩
  | cons e b t ih =>
    obtain ⟨r,hrE,hrV⟩ := ih
    let q := ((.cons (fe e) b (r.cast (hf e (!b)).symm rfl)) :
      Walk target (target (fe e) b) _).cast (hf e b) rfl
    exact ⟨q,by simp [q,edges,hrE],by simp [q,vertices,hrV,hf]⟩

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk

variable {V E W U : Type*} (G : SignedGraph V E)

abbrev OwnerFiber (owner : V → W) (x : W) := {v : V // owner v = x}

abbrev RefinedVertices (x : W) (U : Type*) := {y : W // y ≠ x} ⊕ U

def refinedOwner [DecidableEq W] {owner : V → W} {x : W}
    (label : OwnerFiber owner x → U) (v : V) : RefinedVertices x U :=
  if h : owner v = x then .inr (label ⟨v,h⟩) else .inl ⟨owner v,h⟩

@[simp] theorem refinedOwner_pos [DecidableEq W] {owner : V → W} {x : W}
    (label : OwnerFiber owner x → U) {v : V} (h : owner v = x) :
    refinedOwner label v = Sum.inr (label ⟨v,h⟩) := dif_pos h

@[simp] theorem refinedOwner_neg [DecidableEq W] {owner : V → W} {x : W}
    (label : OwnerFiber owner x → U) {v : V} (h : owner v ≠ x) :
    refinedOwner label v = Sum.inl (⟨owner v,h⟩ : {y // y ≠ x}) := dif_neg h

theorem refinedOwner_onto [DecidableEq W] {owner : V → W} {x : W}
    (label : OwnerFiber owner x → U) (hOwner : Function.Surjective owner)
    (hLabel : Function.Surjective label) : Function.Surjective (refinedOwner label) := by
  rintro (⟨y,hy⟩ | u)
  · obtain ⟨v,hv⟩ := hOwner y
    refine ⟨v,?_⟩
    rw [refinedOwner_neg _ (hv ▸ hy)]
    exact congrArg Sum.inl (Subtype.ext hv)
  · obtain ⟨⟨v,hv⟩,hv'⟩ := hLabel u
    exact ⟨v, (refinedOwner_pos label hv).trans (congrArg Sum.inr hv')⟩

/-- The original edges deleted inside one designated old fiber. -/
noncomputable def fiberEdges {A R : Finset E} {owner : V → W}
    (_h : G.SupportContraction A owner R) (x : W) : Finset E := by
  classical
  exact A.filter (fun e => e ∉ R ∧ owner (G.vertex e false) = x)

@[simp] theorem mem_fiberEdges {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W) (e : E) :
    e ∈ G.fiberEdges h x ↔ e ∈ A ∧ e ∉ R ∧ owner (G.vertex e false) = x := by
  classical
  simp [fiberEdges]

theorem own_fiber_edge {A R : Finset E} {owner : V → W}
    {h : G.SupportContraction A owner R} {x : W} {e : E}
    (he : e ∈ G.fiberEdges h x) (b : Bool) : owner (G.vertex e b) = x := by
  obtain ⟨heA,heR,hx⟩ := (G.mem_fiberEdges h x e).mp he
  cases b
  · exact hx
  · exact (h.deletedInternal e heA heR).symm.trans hx

/-- The multigraph inside a fiber, with its own vertex and edge types,
before applying a local obstruction theorem. -/
noncomputable def fiberGraph {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W) :
    SignedGraph (OwnerFiber owner x) ↥(G.fiberEdges h x) where
  vertex e b := ⟨G.vertex e.val b,G.own_fiber_edge e.property b⟩
  outward e b := G.outward e.val b

variable {G} {A R : Finset E} {owner : V → W}

/-- A local graph contraction inside a single old fiber, expressed in
original edge identities. Its newly retained edges become part of the
global retained support. -/
structure FiberRefinement (h : G.SupportContraction A owner R) (x : W)
    (S : Finset E) (label : OwnerFiber owner x → U) : Prop where
  retained_subset : S ⊆ G.fiberEdges h x
  deletedInternal : ∀ e, (he : e ∈ G.fiberEdges h x) → e ∉ S →
    label ⟨G.vertex e false,G.own_fiber_edge he false⟩ =
    label ⟨G.vertex e true,G.own_fiber_edge he true⟩
  connectedFiber : ∀ u v : OwnerFiber owner x, label u = label v →
    ∃ p : G.ActualWalk u.val v.val, ∀ e ∈ p.edges, e ∈ G.fiberEdges h x ∧ e ∉ S

theorem SupportContraction.refineFiber [DecidableEq W] [DecidableEq E]
    (h : G.SupportContraction A owner R) {x : W} {S : Finset E}
    {label : OwnerFiber owner x → U} (loc : G.FiberRefinement h x S label) :
    G.SupportContraction A (refinedOwner label) (R ∪ S) := by
  classical
  refine ⟨?_,?_,?_⟩
  · exact Finset.union_subset h.retained_subset
      (fun e he => ((G.mem_fiberEdges h x e).mp (loc.retained_subset he)).1)
  · intro e heA heNot
    have heNR : e ∉ R := fun he => heNot (Finset.mem_union_left _ he)
    have heNS : e ∉ S := fun he => heNot (Finset.mem_union_right _ he)
    have hEnds := h.deletedInternal e heA heNR
    by_cases hf : owner (G.vertex e false) = x
    · have ht : owner (G.vertex e true) = x := hEnds.symm.trans hf
      have heF := (G.mem_fiberEdges h x e).mpr ⟨heA,heNR,hf⟩
      rw [refinedOwner_pos _ hf,refinedOwner_pos _ ht]
      exact congrArg Sum.inr (loc.deletedInternal e heF heNS)
    · have ht : owner (G.vertex e true) ≠ x := fun ht => hf (hEnds.trans ht)
      rw [refinedOwner_neg _ hf,refinedOwner_neg _ ht]
      exact congrArg Sum.inl (Subtype.ext hEnds)
  · intro u v huv
    by_cases hu : owner u = x <;> by_cases hv : owner v = x
    · have hq := Sum.inr.inj (show Sum.inr (label ⟨u,hu⟩) =
          (Sum.inr (label ⟨v,hv⟩) : RefinedVertices x U) from by
          simpa [refinedOwner_pos _ hu,refinedOwner_pos _ hv] using huv)
      obtain ⟨p,hp⟩ := loc.connectedFiber ⟨u,hu⟩ ⟨v,hv⟩ hq
      refine ⟨p,?_⟩
      intro e he
      obtain ⟨hEF,hES⟩ := hp e he
      obtain ⟨hEA,hER,_⟩ := (G.mem_fiberEdges h x e).mp hEF
      exact ⟨hEA,fun hMem => (Finset.mem_union.mp hMem).elim hER hES⟩
    · rw [refinedOwner_pos _ hu,refinedOwner_neg _ hv] at huv
      cases huv
    · rw [refinedOwner_neg _ hu,refinedOwner_pos _ hv] at huv
      cases huv
    · rw [refinedOwner_neg _ hu,refinedOwner_neg _ hv] at huv
      have heq := congrArg Subtype.val (Sum.inl.inj huv)
      obtain ⟨p,hp⟩ := h.connectedFiber u v heq
      refine ⟨p,?_⟩
      intro e he
      refine ⟨(hp e he).1,?_⟩
      intro hin
      rcases Finset.mem_union.mp hin with hER | hES
      · exact (hp e he).2 hER
      · have hEF := loc.retained_subset hES
        have hout := h.fiber_walk_footprint p hp _ (p.end_mem_vertices_of_edge he false)
        exact hu (hout.symm.trans (G.own_fiber_edge hEF false))

/-- Translate a local contraction of the subtype fiber graph into the
original support certificate consumed by the global refinement. -/
theorem FiberRefinement.ofSupportContraction
    (h : G.SupportContraction A owner R) (x : W) {label : OwnerFiber owner x → U}
    {D : Finset (↥(G.fiberEdges h x))}
    (loc : (G.fiberGraph h x).SupportContraction Finset.univ label D) :
    G.FiberRefinement h x (SupportContraction.flattenRetained D) label := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨f,_,rfl⟩ := (SupportContraction.mem_flattenRetained _ _).mp he
    exact f.property
  · intro e he hNot
    let f : ↥(G.fiberEdges h x) := ⟨e,he⟩
    have hfNot : f ∉ D := fun hf => hNot
      ((SupportContraction.mem_flattenRetained _ _).mpr ⟨f,hf,rfl⟩)
    exact loc.deletedInternal f (Finset.mem_univ _) hfNot
  · intro u v huv
    obtain ⟨p,hp⟩ := loc.connectedFiber u v huv
    obtain ⟨q,hq,_⟩ := p.exists_map_vertices_edges Subtype.val Subtype.val (fun _ _ => rfl)
    refine ⟨q,?_⟩
    intro e he
    rw [hq] at he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    refine ⟨f.property,?_⟩
    intro hfIn
    obtain ⟨f',hf',heq⟩ := (SupportContraction.mem_flattenRetained _ _).mp hfIn
    exact (hp f hf).2 ((Subtype.ext heq : f' = f) ▸ hf')

theorem exists_restrict_fiber_walk (h : G.SupportContraction A owner R) (x : W)
    {u v : V} (p : G.ActualWalk u v) (hp : ∀ e ∈ p.edges, e ∈ G.fiberEdges h x)
    (hu : owner u = x) (hv : owner v = x) :
    ∃ q : (G.fiberGraph h x).ActualWalk ⟨u,hu⟩ ⟨v,hv⟩, q.edges.map Subtype.val = p.edges := by
  induction p with
  | nil u =>
    let q := Remaining.Data.Walk.nil (ends := (G.fiberGraph h x).vertex)
      (⟨u,hu⟩ : OwnerFiber owner x)
    exact ⟨q,rfl⟩
  | cons e b p ih =>
    let f : ↥(G.fiberEdges h x) := ⟨e,hp e List.mem_cons_self⟩
    obtain ⟨q,hq⟩ := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
      (G.own_fiber_edge f.property (!b)) hv
    refine ⟨.cons f b q,?_⟩
    change f.val :: q.edges.map Subtype.val = e :: p.edges
    rw [hq]

/-- Each original fiber gives an actual connected multigraph, suitable
for further decomposition or a local two-pair obstruction. -/
theorem SupportContraction.fiberGraph_preconnected [Fintype V] [DecidableEq V] [DecidableEq E]
    (h : G.SupportContraction A owner R) (x : W) : (G.fiberGraph h x).underlying.Preconnected := by
  classical
  intro u v
  obtain ⟨p,hp⟩ := h.connectedFiber u.val v.val (u.property.trans v.property.symm)
  have hMem : ∀ e ∈ p.edges, e ∈ G.fiberEdges h x := by
    intro e he
    obtain ⟨heA,heR⟩ := hp e he
    have hE := h.fiber_walk_footprint p hp _ (p.end_mem_vertices_of_edge he false)
    exact (G.mem_fiberEdges h x e).mpr ⟨heA,heR,hE.trans u.property⟩
  obtain ⟨q,_⟩ := G.exists_restrict_fiber_walk h x p hMem u.property v.property
  have hUniv : (G.fiberGraph h x).underlyingOn Set.univ = (G.fiberGraph h x).underlying := by
    ext a b
    simp [underlyingOn, underlying, Adj]
  rw [← hUniv,← Finset.coe_univ]
  exact (G.fiberGraph h x).reachable_of_actualWalk _ q (fun _ _ => Finset.mem_univ _)

end Flow8.SignedGraph
