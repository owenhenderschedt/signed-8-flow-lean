import Flow8.CRT
import SeymourSixFlow
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Lemmas.mem_cutEdges
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.mem_outStar
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.mem_inStar

/-! The ordinary group-valued 6-flow input.  The edge indices are retained when
passing to the graph model used by SeymourSixFlow, so loops and parallel edges
are allowed on both sides. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} (G : SignedGraph V E)

/-- In the ordinary case the unique outward end is the source. -/
def ordinarySource (e : E) : V :=
  if G.outward e false then G.vertex e false else G.vertex e true

/-- In the ordinary case the unique inward end is the target. -/
def ordinaryTarget (e : E) : V :=
  if G.outward e false then G.vertex e true else G.vertex e false

variable [Fintype V] [Fintype E]

/-- Forget signs and retain the canonical orientation of positive edges. -/
def ordinaryDigraph : FiniteDirectedMultigraph V E where
  toGraph :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun e x y =>
        (x = G.vertex e false ∧ y = G.vertex e true) ∨
        (x = G.vertex e true ∧ y = G.vertex e false)
      isLink_symm := fun {_} _ => ⟨by
        rintro x y (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact Or.inr ⟨rfl,rfl⟩
        · exact Or.inl ⟨rfl,rfl⟩⟩
      eq_or_eq_of_isLink_of_isLink := by
        rintro e x y v w (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp
      edge_mem_iff_exists_isLink := by
        intro e
        refine ⟨fun _ => ⟨G.vertex e false,G.vertex e true,Or.inl ⟨rfl,rfl⟩⟩,
          fun _ => Set.mem_univ _⟩
      left_mem_of_isLink := fun {_ _ _} _ => Set.mem_univ _ }
  source := G.ordinarySource
  target := G.ordinaryTarget
  isLink_source_target := by
    intro e _
    cases he : G.outward e false
    · exact Or.inr ⟨by simp [ordinarySource, he],by simp [ordinaryTarget, he]⟩
    · exact Or.inl ⟨by simp [ordinarySource, he],by simp [ordinaryTarget, he]⟩
  vertexSet_finite := Set.toFinite Set.univ
  edgeSet_finite := Set.toFinite Set.univ

variable [DecidableEq V]

/-- Crossing a cut has the same meaning in both representations. -/
theorem mem_ordinary_cutEdges (S : Finset V) (e : E) :
    e ∈ cutEdges G.ordinaryDigraph (S : Set V) (S : Set V)ᶜ ↔ e ∈ G.boundary S := by
  rw [mem_cutEdges, G.mem_boundary_iff]
  change (∃ x y,
    ((x = G.vertex e false ∧ y = G.vertex e true) ∨
      (x = G.vertex e true ∧ y = G.vertex e false)) ∧ x ∈ S ∧ y ∉ S) ↔ _
  constructor
  · rintro ⟨x,y,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),hx,hy⟩
    · simp [hx,hy]
    · simp [hx,hy]
  · intro h
    by_cases hx : G.vertex e false ∈ S <;> by_cases hy : G.vertex e true ∈ S
    · simp [hx,hy] at h
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,hx,hy⟩
    · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,hy,hx⟩
    · simp [hx,hy] at h

theorem ordinaryDigraph_twoEdgeConnected
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundary S).card) :
    IsTwoEdgeConnected G.ordinaryDigraph := by
  classical
  intro X Y hX hY hdis hcover
  have hY' : Y = Xᶜ := by
    ext v
    constructor
    · intro hv hx
      exact Set.disjoint_left.mp hdis hx hv
    · intro hv
      have hv' : v ∈ X ∪ Y := hcover ▸ Set.mem_univ v
      exact hv'.resolve_left hv
  let S := (Set.toFinite X).toFinset
  have hS : (S : Set V) = X := (Set.toFinite X).coe_toFinset
  have hs : S.Nonempty := by
    obtain ⟨v,hv⟩ := hX
    refine ⟨v,?_⟩
    change v ∈ (S : Set V)
    rw [hS]
    exact hv
  have hs' : S ≠ Finset.univ := by
    intro ht
    obtain ⟨v,hv⟩ := hY
    have hv' : v ∈ S := ht ▸ Finset.mem_univ v
    exact (hY' ▸ hv) (by rwa [← hS])
  have hEq :
      cutEdges G.ordinaryDigraph X Y = (G.boundary S : Set E) := by
    rw [hY', ← hS]
    ext e
    exact G.mem_ordinary_cutEdges S e
  rw [hEq, Set.ncard_coe_finset]
  exact hcut S hs hs'

/-- The integer incidence signs in our modular net agree with the orientation
of the ordinary multigraph. The outgoing and incoming terms of a loop both
appear and cancel. -/
theorem modularNet_eq_ordinaryStarDiff {A : Type*} [Ring A]
    (hpos : ∀ e, ¬ G.negative e) (f : E → A) (v : V) :
    G.modularNet f v =
      (∑ e ∈ (finite_outStar G.ordinaryDigraph v).toFinset, f e) -
        ∑ e ∈ (finite_inStar G.ordinaryDigraph v).toFinset, f e := by
  classical
  have hout : (finite_outStar G.ordinaryDigraph v).toFinset =
      Finset.univ.filter (fun e => G.ordinarySource e = v) := by
    ext e
    simp [mem_outStar, ordinaryDigraph]
  have hin : (finite_inStar G.ordinaryDigraph v).toFinset =
      Finset.univ.filter (fun e => G.ordinaryTarget e = v) := by
    ext e
    simp [mem_inStar, ordinaryDigraph]
  rw [hout,hin,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  unfold modularNet
  apply Finset.sum_congr rfl
  intro e _
  have hne := hpos e
  cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
    simp [negative,h0,h1] at hne
  all_goals
    by_cases hs : G.vertex e false = v <;> by_cases ht : G.vertex e true = v <;>
      simp [hs,ht,ordinarySource,ordinaryTarget,sign,h0,h1,sub_eq_add_neg,add_comm]
theorem ordinaryDigraph_flow_iff {A : Type*} [Ring A]
    (hpos : ∀ e, ¬ G.negative e) (f : E → A) :
    IsAFlow G.ordinaryDigraph f ↔ ∀ v, G.modularNet f v = 0 := by
  unfold IsAFlow
  simp_rw [G.modularNet_eq_ordinaryStarDiff hpos f, sub_eq_zero]

/-- Seymour's group-valued theorem on positive signed graphs, retaining both
ends of every loop and the individual labels of parallel edges. -/
theorem hasBalancedTwoThree_of_positive_twoEdgeConnected
    (hpos : ∀ e, ¬ G.negative e)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundary S).card) :
    G.HasBalancedTwoThree := by
  classical
  obtain ⟨f,hf,hfNZ⟩ := Seymour G.ordinaryDigraph (G.ordinaryDigraph_twoEdgeConnected hcut)
  refine ⟨f, fun e h => hfNZ ⟨e, Set.mem_univ e, h⟩,
    (G.ordinaryDigraph_flow_iff hpos f).mp hf, ?_⟩
  have : IsEmpty {e : E // G.negative e ∧ (f e).1 ≠ 0} := ⟨fun e => hpos e e.property.1⟩
  simp

theorem hasBalancedModSix_of_positive_twoEdgeConnected
    (hpos : ∀ e, ¬ G.negative e)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundary S).card) :
    G.HasBalancedModSix :=
  G.balanced_mod_six_iff_two_three.mpr
    (G.hasBalancedTwoThree_of_positive_twoEdgeConnected hpos hcut)

end Flow8.SignedGraph
