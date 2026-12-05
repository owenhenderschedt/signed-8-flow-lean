import Flow8.DevosSeed.LLZPrecontractionInput
import Flow8.DevosSeed.CircularFrame

/-! Undo the positive *bridge* contraction after choosing an ordered
positive minor. Only the selected edges inside the positive cyclic
core are contracted in the final signed graph. Every discarded
degree-two vertex is restored. -/
namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed.CircleInterval
open SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)

noncomputable abbrev PosEdges := Q.quotient.positiveOn Finset.univ

theorem mem_posEdges_iff (e : ↥(G.bridgeRetained A)) :
    e ∈ Q.PosEdges ↔ e.val.val ∈ G.positiveCycleCore A := by
  classical
  constructor
  · intro he
    have hp : e.val.val ∈ G.positiveOn A :=
      G.mem_positiveOn.mpr ⟨e.val.property,(Q.quotient.mem_positiveOn.mp he).2⟩
    by_contra hn
    exact (G.mem_bridgeRetained.mp e.property) (Finset.mem_sdiff.mpr ⟨hp,hn⟩)
  · intro he
    exact Q.quotient.mem_positiveOn.mpr ⟨Finset.mem_univ _,
      (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp he).1).2⟩

noncomputable def coreEdge (_Q : G.PositiveBridgeReduction A) {e : E} (he : e ∈ G.positiveCycleCore A) :
    ↥(G.bridgeRetained A) :=
  ⟨⟨e,(G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp he).1).1⟩,
    G.mem_bridgeRetained.mpr (fun h => (Finset.mem_sdiff.mp h).2 he)⟩

@[simp] theorem coreEdge_value {e : E} (he : e ∈ G.positiveCycleCore A) :
    (Q.coreEdge he).val.val = e := rfl

theorem posEdge_vertex_value (e : ↥(G.bridgeRetained A)) (he : e ∈ Q.PosEdges) (b : Bool) :
    (Q.quotient.vertex e b).val = G.vertex e.val.val b := by
  have hm := (G.mem_edgesInside.mp (Q.core_inside ((Q.mem_posEdges_iff e).mp he))).2
  have hU : G.vertex e.val.val b ∈ Q.core := by cases b <;> simp_all
  exact congrArg Subtype.val (Q.fixes_core ⟨G.vertex e.val.val b,hU⟩)

section Minor

variable {k : ℕ} {T : PairTerminals (↥Q.core) k}
variable (M : OrderedPairMinor Q.quotient Q.PosEdges T)

noncomputable def minorKept : Finset E :=
  traceSupport (traceSupport M.retained)

theorem mem_minorKept {e : E} :
    e ∈ Q.minorKept M ↔ ∃ d ∈ M.retained, d.val.val = e := by
  constructor
  · intro he
    obtain ⟨d,hd,rfl⟩ := (mem_traceSupport _ _).mp he
    obtain ⟨f,hf,rfl⟩ := (mem_traceSupport _ _).mp hd
    exact ⟨f,hf,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    exact (mem_traceSupport _ _).mpr ⟨d.val,(mem_traceSupport _ _).mpr ⟨d,hd,rfl⟩,rfl⟩

theorem minorKept_subset : Q.minorKept M ⊆ G.positiveCycleCore A := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := (Q.mem_minorKept M).mp he
  exact (Q.mem_posEdges_iff d).mp (M.retainedSub hd)

noncomputable def contracted : Finset E :=
  G.positiveCycleCore A \ Q.minorKept M

noncomputable def retained : Finset E :=
  A \ Q.contracted M

theorem contracted_positive (e : E) (he : e ∈ Q.contracted M) : ¬ G.negative e :=
  (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp (Finset.mem_sdiff.mp he).1).1).2

theorem contracted_subset : Q.contracted M ⊆ A :=
  fun e he => (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp (Finset.mem_sdiff.mp he).1).1).1

theorem contracted_disjoint_retained : Disjoint (Q.contracted M) (Q.retained M) :=
  Finset.disjoint_sdiff

theorem contracted_union_retained : Q.contracted M ∪ Q.retained M = A :=
  Finset.union_sdiff_of_subset (Q.contracted_subset M)

theorem coreEdge_not_retained {e : E} (he : e ∈ Q.contracted M) :
    Q.coreEdge (Finset.mem_sdiff.mp he).1 ∉ M.retained := by
  intro h
  exact (Finset.mem_sdiff.mp he).2 ((Q.mem_minorKept M).mpr ⟨_,h,rfl⟩)

theorem minor_edge_contracts (e : ↥(G.bridgeRetained A)) (hP : e ∈ Q.PosEdges) (hn : e ∉ M.retained) :
    e.val.val ∈ Q.contracted M := by
  refine Finset.mem_sdiff.mpr ⟨(Q.mem_posEdges_iff e).mp hP,?_⟩
  intro he
  obtain ⟨d,hd,heq⟩ := (Q.mem_minorKept M).mp he
  exact hn ((Subtype.ext (Subtype.ext heq) : d = e) ▸ hd)

theorem minorKept_subset_retained : Q.minorKept M ⊆ Q.retained M := by
  intro e he
  have heP := Q.minorKept_subset M he
  have heA := (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp heP).1).1
  exact Finset.mem_sdiff.mpr ⟨heA,fun h => (Finset.mem_sdiff.mp h).2 he⟩

/-- The original core is identified by the minor owner. Every vertex
outside it, including every original subdivision vertex, stands alone. -/
noncomputable def liftedOwner (v : V) : Sum (Fin M.vertexCount) {v : V // v ∉ Q.core} :=
  if hv : v ∈ Q.core then Sum.inl (M.owner ⟨v,hv⟩) else Sum.inr ⟨v,hv⟩

@[simp] theorem liftedOwner_core (v : ↥Q.core) : Q.liftedOwner M v.val = .inl (M.owner v) := by
  classical
  exact dif_pos v.property

@[simp] theorem liftedOwner_outside {v : V} (hv : v ∉ Q.core) :
    Q.liftedOwner M v = .inr ⟨v,hv⟩ := by
  classical
  exact dif_neg hv

theorem liftedOwner_onto : Function.Surjective (Q.liftedOwner M) := by
  rintro (i|v)
  · obtain ⟨u,hu⟩ := M.ownerOnto i
    exact ⟨u.val,(Q.liftedOwner_core M u).trans (congrArg Sum.inl hu)⟩
  · exact ⟨v.val,Q.liftedOwner_outside M v.property⟩

theorem liftedOwner_eq_of_contracted_edge (e : E) (he : e ∈ Q.contracted M) :
    Q.liftedOwner M (G.vertex e false) = Q.liftedOwner M (G.vertex e true) := by
  let d := Q.coreEdge (Finset.mem_sdiff.mp he).1
  have hd : d ∈ Q.PosEdges := (Q.mem_posEdges_iff _).mpr (Finset.mem_sdiff.mp he).1
  have h0 : (Q.quotient.vertex d false).val = G.vertex e false := Q.posEdge_vertex_value d hd false
  have h1 : (Q.quotient.vertex d true).val = G.vertex e true := Q.posEdge_vertex_value d hd true
  rw [← h0,← h1,Q.liftedOwner_core,Q.liftedOwner_core]
  exact congrArg Sum.inl (M.deletedInternal d hd (Q.coreEdge_not_retained M he))

/-- Exact connected fibres in the original support. -/
theorem liftedOwner_eq_iff_reachable (u v : V) :
    Q.liftedOwner M u = Q.liftedOwner M v ↔
      (G.underlyingOn (↑(Q.contracted M) : Set E)).Reachable u v := by
  classical
  constructor
  · intro h
    by_cases hu : u ∈ Q.core <;> by_cases hv : v ∈ Q.core
    · have h' : M.owner ⟨u,hu⟩ = M.owner ⟨v,hv⟩ := by
        rw [Q.liftedOwner_core M ⟨u,hu⟩,Q.liftedOwner_core M ⟨v,hv⟩] at h
        exact Sum.inl.inj h
      obtain ⟨p,hp⟩ := M.connectedFiber ⟨u,hu⟩ ⟨v,hv⟩ h'
      let D := Q.PosEdges \ M.retained
      have hW : (Q.quotient.underlyingOn (↑D : Set ↥(G.bridgeRetained A))).Reachable
          ⟨u,hu⟩ ⟨v,hv⟩ :=
        Q.quotient.reachable_of_actualWalk D p (fun e he => Finset.mem_sdiff.mpr (hp e he))
      let φ : (Q.quotient.underlyingOn (↑D : Set ↥(G.bridgeRetained A))) →g
          (G.underlyingOn (↑(Q.contracted M) : Set E)) :=
        { toFun := Subtype.val
          map_rel' := by
            rintro x y ⟨hne,e,he,b,hx,hy⟩
            obtain ⟨hE,hN⟩ := Finset.mem_sdiff.mp he
            exact ⟨fun h => hne (Subtype.ext h),e.val.val,Q.minor_edge_contracts M e hE hN,b,
              (Q.posEdge_vertex_value e hE b).symm.trans (congrArg Subtype.val hx),
              (Q.posEdge_vertex_value e hE (!b)).symm.trans (congrArg Subtype.val hy)⟩ }
      exact hW.map φ
    · rw [Q.liftedOwner_core M ⟨u,hu⟩,Q.liftedOwner_outside M hv] at h
      cases h
    · rw [Q.liftedOwner_outside M hu,Q.liftedOwner_core M ⟨v,hv⟩] at h
      cases h
    · rw [Q.liftedOwner_outside M hu,Q.liftedOwner_outside M hv] at h
      have hu' : u = v := congrArg Subtype.val (Sum.inr.inj h)
      rw [hu']
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h p ih =>
      obtain ⟨_,e,he,b,hu,hv⟩ := h
      apply Eq.trans _ ih
      rw [← hu,← hv]
      cases b
      · exact Q.liftedOwner_eq_of_contracted_edge M e he
      · exact (Q.liftedOwner_eq_of_contracted_edge M e he).symm

/-- Compare the quotient on connected component types with the explicit
chart, including all restored original vertices. -/
noncomputable def componentEquiv :
    G.supportComponent (Q.contracted M) ≃ Sum (Fin M.vertexCount) {v : V // v ∉ Q.core} := by
  classical
  let f : G.supportComponent (Q.contracted M) → Sum (Fin M.vertexCount) {v : V // v ∉ Q.core} :=
    Quot.lift (Q.liftedOwner M) (fun u v h => (Q.liftedOwner_eq_iff_reachable M u v).mpr h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro c d h
    induction c using ConnectedComponent.ind
    rename_i u
    induction d using ConnectedComponent.ind
    rename_i v
    exact ConnectedComponent.sound ((Q.liftedOwner_eq_iff_reachable M u v).mp h)
  · intro w
    obtain ⟨v,rfl⟩ := Q.liftedOwner_onto M w
    exact ⟨G.supportComponentOf (Q.contracted M) v,rfl⟩

@[simp] theorem componentEquiv_mk (v : V) :
    Q.componentEquiv M (G.supportComponentOf (Q.contracted M) v) = Q.liftedOwner M v := rfl

/-- The vertex chart maps positive minor vertices into the full signed
quotient without losing the vertices of negative subdivided links. -/
noncomputable def minorVertex (i : Fin M.vertexCount) :
    G.supportComponent (Q.contracted M) :=
  (Q.componentEquiv M).symm (.inl i)

theorem minorVertex_injective : Function.Injective (Q.minorVertex M) := by
  intro i j h
  exact Sum.inl.inj ((Q.componentEquiv M).symm.injective h)

noncomputable def minorEdge (e : ↥M.retained) : ↥(Q.retained M) :=
  ⟨e.val.val.val,Q.minorKept_subset_retained M ((Q.mem_minorKept M).mpr ⟨e.val,e.property,rfl⟩)⟩

theorem minorEdge_injective : Function.Injective (Q.minorEdge M) := by
  intro d e h
  have he : d.val.val.val = e.val.val.val := congrArg (fun x : ↥(Q.retained M) => x.val) h
  exact Subtype.ext (Subtype.ext (Subtype.ext he))

@[simp] theorem minorEdge_vertex (e : ↥M.retained) (b : Bool) :
    (G.supportQuotient (Q.contracted M) (Q.retained M)).vertex (Q.minorEdge M e) b =
      Q.minorVertex M ((quotientBy Q.quotient M.owner M.retained).vertex e b) := by
  apply (Q.componentEquiv M).injective
  change Q.liftedOwner M (G.vertex e.val.val.val b) =
    (Q.componentEquiv M) ((Q.componentEquiv M).symm (.inl (M.owner (Q.quotient.vertex e.val b))))
  rw [Equiv.apply_symm_apply,← Q.posEdge_vertex_value e.val (M.retainedSub e.property) b,
    Q.liftedOwner_core]

noncomputable def rimVertexAt (i : Fin M.boundary.length) :
    G.supportComponent (Q.contracted M) :=
  Q.minorVertex M (M.boundary.vertexAt i)

noncomputable def rimEdgeAt (i : Fin M.boundary.length) : ↥(Q.retained M) :=
  Q.minorEdge M (M.boundary.edgeAt i)

theorem rimVertexAt_injective : Function.Injective (Q.rimVertexAt M) :=
  (Q.minorVertex_injective M).comp M.boundary.vertexDistinct

theorem rimEdgeAt_injective : Function.Injective (Q.rimEdgeAt M) :=
  (Q.minorEdge_injective M).comp M.boundary.edgeDistinct

theorem rim_step (i : Fin M.boundary.length) :
    ∃ b : Bool,
      (G.supportQuotient (Q.contracted M) (Q.retained M)).vertex (Q.rimEdgeAt M i) b =
        Q.rimVertexAt M i ∧
      (G.supportQuotient (Q.contracted M) (Q.retained M)).vertex (Q.rimEdgeAt M i) (!b) =
        Q.rimVertexAt M (next i) := by
  obtain ⟨b,h₀,h₁⟩ := M.boundary.step i
  exact ⟨b,(Q.minorEdge_vertex M _ b).trans (congrArg (Q.minorVertex M) h₀),
    (Q.minorEdge_vertex M _ (!b)).trans (congrArg (Q.minorVertex M) h₁)⟩

end Minor
end Flow8.SignedGraph.PositiveBridgeReduction
