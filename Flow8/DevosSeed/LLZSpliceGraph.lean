import Flow8.DevosSeed.LLZRefineFiber

/-! Literal graph replacement of a contracted vertex by a local
minor. This identifies the generic splice with the actual refinement
on original retained edge labels, including parallel edges. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction

variable {W J U L : Type*}

def spliceOldEnd [DecidableEq W] (H : SignedGraph W J) (x : W)
    (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U) (e : J) (b : Bool) :
    RefinedVertices x U :=
  if h : H.vertex e b = x then .inr (hinge e b h) else .inl ⟨H.vertex e b,h⟩

/-- Replace vertex `x` by the local graph `F`, attaching an old
incidence at `x` to its indicated local vertex. -/
def spliceVertex [DecidableEq W] (H : SignedGraph W J) (F : SignedGraph U L) (x : W)
    (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U) :
    SignedGraph (RefinedVertices x U) (J ⊕ L) where
  vertex
    | .inl e => H.spliceOldEnd x hinge e
    | .inr e => fun b => .inr (F.vertex e b)
  outward
    | .inl e => H.outward e
    | .inr e => F.outward e

def collapseSplicedVertex (x : W) : RefinedVertices x U → W :=
  Sum.elim Subtype.val (fun _ => x)

@[simp] theorem collapseSplicedVertex_spliceOldEnd [DecidableEq W] (H : SignedGraph W J) (x : W)
    (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U) (e : J) (b : Bool) :
    collapseSplicedVertex x (H.spliceOldEnd x hinge e b) = H.vertex e b := by
  by_cases h : H.vertex e b = x <;> simp [spliceOldEnd,h,collapseSplicedVertex]

@[simp] theorem spliceOldEnd_inl [DecidableEq W] (H : SignedGraph W J) {x : W}
    (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U) (e : J) (b : Bool)
    (h : H.vertex e b ≠ x) :
    H.spliceOldEnd x hinge e b = .inl ⟨H.vertex e b,h⟩ :=
  dif_neg h

@[simp] theorem spliceOldEnd_inr [DecidableEq W] (H : SignedGraph W J) {x : W}
    (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U) (e : J) (b : Bool)
    (h : H.vertex e b = x) :
    H.spliceOldEnd x hinge e b = .inr (hinge e b h) :=
  dif_pos h

section Refinement

variable {V E : Type*} {G : SignedGraph V E} {A R : Finset E} {owner : V → W}
variable (h : G.SupportContraction A owner R) (x : W)
variable [DecidableEq E]

private def flattenLocalEdge {D : Finset (↥(G.fiberEdges h x))} (e : ↥D) : E := e.val.val

/-- The refined support consists of a disjoint sum of old retained edges
and newly retained local edges. -/
noncomputable def refinementEdgeEquiv (D : Finset (↥(G.fiberEdges h x))) :
    (↥R ⊕ ↥D) ≃ ↥(R ∪ SupportContraction.flattenRetained D) := by
  classical
  let F : (↥R ⊕ ↥D) → ↥(R ∪ SupportContraction.flattenRetained D) :=
    Sum.elim (fun e => ⟨e.val,Finset.mem_union_left _ e.property⟩)
      (fun e => ⟨flattenLocalEdge h x e,Finset.mem_union_right _
        ((SupportContraction.mem_flattenRetained _ _).mpr ⟨e.val,e.property,rfl⟩)⟩)
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro (e | e) (f | f) hEq
    · have hf := congrArg (fun j : ↥(R ∪ SupportContraction.flattenRetained D) => j.val) hEq
      exact congrArg Sum.inl (Subtype.ext hf)
    · have he : e.val = f.val.val := congrArg Subtype.val hEq
      exact (((G.mem_fiberEdges h x f.val.val).mp f.val.property).2.1 (he ▸ e.property)).elim
    · have he : e.val.val = f.val := congrArg Subtype.val hEq
      exact (((G.mem_fiberEdges h x e.val.val).mp e.val.property).2.1 (he.symm ▸ f.property)).elim
    · have hf := congrArg (fun j : ↥(R ∪ SupportContraction.flattenRetained D) => j.val) hEq
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext hf))
  · rintro ⟨e,he⟩
    rcases Finset.mem_union.mp he with he | he
    · exact ⟨.inl ⟨e,he⟩,rfl⟩
    · obtain ⟨d,hd,rfl⟩ := (SupportContraction.mem_flattenRetained _ _).mp he
      exact ⟨.inr ⟨d,hd⟩,rfl⟩

@[simp] theorem refinementEdgeEquiv_inl (D : Finset (↥(G.fiberEdges h x))) (e : ↥R) :
    (refinementEdgeEquiv h x D (.inl e)).val = e.val := rfl

@[simp] theorem refinementEdgeEquiv_inr (D : Finset (↥(G.fiberEdges h x))) (e : ↥D) :
    (refinementEdgeEquiv h x D (.inr e)).val = e.val.val := rfl

/-- The hinge for refining an actual original fiber simply records the
new label of the corresponding original endpoint. -/
def refinementHinge (label : OwnerFiber owner x → U)
    (e : ↥R) (b : Bool) (he : (quotientBy G owner R).vertex e b = x) : U :=
  label ⟨G.vertex e.val b,he⟩

/-- Incidences in the exact refinement are the incidences of the
spliced old/local graph after the edge equivalence. -/
theorem refinement_vertex [DecidableEq W] (label : OwnerFiber owner x → U)
    (D : Finset (↥(G.fiberEdges h x))) (e : ↥R ⊕ ↥D) (b : Bool) :
    (quotientBy G (refinedOwner label) (R ∪ SupportContraction.flattenRetained D)).vertex
      (refinementEdgeEquiv h x D e) b =
    ((quotientBy G owner R).spliceVertex (quotientBy (G.fiberGraph h x) label D)
      x (refinementHinge (G := G) x label)).vertex e b := by
  cases e with
  | inl e => rfl
  | inr e =>
    exact refinedOwner_pos label (G.own_fiber_edge e.val.property b)

theorem refinement_outward [DecidableEq W] (label : OwnerFiber owner x → U)
    (D : Finset (↥(G.fiberEdges h x))) (e : ↥R ⊕ ↥D) (b : Bool) :
    (quotientBy G (refinedOwner label) (R ∪ SupportContraction.flattenRetained D)).outward
      (refinementEdgeEquiv h x D e) b =
    ((quotientBy G owner R).spliceVertex (quotientBy (G.fiberGraph h x) label D)
      x (refinementHinge (G := G) x label)).outward e b := by
  cases e <;> rfl

end Refinement
end Flow8.SignedGraph
