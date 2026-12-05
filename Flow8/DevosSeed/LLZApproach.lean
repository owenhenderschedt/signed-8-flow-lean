import Flow8.DevosSeed.LLZTwoCuts
import Flow8.DevosSeed.LinkageSets

/-! Approaches to the perimeter used by LLZ Claim 6.5. Each is an
actual simple path touching the perimeter only at its named endpoint. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk
open SimpleGraph

variable {V E : Type*} {G : SignedGraph V E} {k : ℕ} {T : PairTerminals V k}

namespace OrderedBoundary

variable (B : OrderedBoundary G T)

structure Approach (z : V) (a : Fin B.length) where
  walk : G.ActualWalk z (B.vertexAt a)
  simple : walk.vertices.Nodup
  hit : ∀ i, B.vertexAt i ∈ walk.vertices → i = a

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem exists_approach_from_walk {z : V} {a : Fin B.length}
    (p : (G.underlyingOn (↑(Finset.univ : Finset E) : Set E)).Walk z (B.vertexAt a)) :
    ∃ b, ∃ q : B.Approach z b, ∀ u ∈ q.walk.vertices, u ∈ p.support := by
  classical
  let X : Finset V := Finset.univ.image B.vertexAt
  have ha : B.vertexAt a ∈ X := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  let p' := p.toPath
  obtain ⟨v,q,hv,hPrefix,hFirst⟩ :=
    Linkage.first_hit _ X p'.val ha
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hv
  let q' := q.copy rfl hb.symm
  obtain ⟨r,hrV,_,_⟩ := G.exists_lift_supported_walk Finset.univ q'
  have hSupport : q'.support = q.support := by simp [q']
  have hN : r.vertices.Nodup := by
    rw [hrV,hSupport]
    exact hPrefix.sublist.nodup p'.prop.support_nodup
  refine ⟨b,⟨r,hN,?_⟩,?_⟩
  · intro i hi
    apply B.vertexDistinct
    exact (hFirst _ (hSupport ▸ (hrV ▸ hi)) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans hb.symm
  · intro u hu
    exact SimpleGraph.Walk.support_toPath_subset_support p (hPrefix.subset (hSupport ▸ (hrV ▸ hu)))

def perimeterEdges : Finset E := Finset.univ.image B.edgeAt

noncomputable def detourEdges : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ∀ i, B.edgeAt i ≠ e)

@[simp] theorem mem_perimeterEdges (e : E) :
    e ∈ B.perimeterEdges ↔ ∃ i, B.edgeAt i = e := by simp [perimeterEdges]

@[simp] theorem mem_detourEdges (e : E) :
    e ∈ B.detourEdges ↔ ∀ i, B.edgeAt i ≠ e := by
  classical
  simp [detourEdges]

theorem underlyingOn_detourEdges :
    G.underlyingOn (↑B.detourEdges : Set E) = G.underlyingOn {e | ∀ i, B.edgeAt i ≠ e} := by
  congr 1
  ext e
  exact B.mem_detourEdges e

theorem Approach.detour_only {z : V} {a : Fin B.length} (p : B.Approach z a)
    (hn : 2 ≤ B.length) : ∀ e ∈ p.walk.edges, e ∈ B.detourEdges := by
  intro e he
  apply (B.mem_detourEdges e).mpr
  intro i heq
  obtain ⟨b,h₁,h₂⟩ := B.step i
  have hp₁ := p.hit i ((heq ▸ h₁) ▸ p.walk.end_mem_vertices_of_edge he b)
  have hp₂ := p.hit (next i) ((heq ▸ h₂) ▸ p.walk.end_mem_vertices_of_edge he (!b))
  exact next_ne_self_of_two hn i (hp₂.trans hp₁.symm)

theorem Approach.label_eq {z : V} {a : Fin B.length} (p : B.Approach z a)
    (hn : 2 ≤ B.length) :
    B.detourLabel z = B.detourLabel (B.vertexAt a) := by
  apply ConnectedComponent.sound
  rw [← B.underlyingOn_detourEdges]
  exact G.reachable_of_actualWalk B.detourEdges p.walk (p.detour_only B hn)

/-- A simple off-perimeter path cannot have an intermediate perimeter
vertex in a cubic graph, since that would consume four incidences. -/
theorem exists_approach_of_label {z : V} {a : Fin B.length}
    (hZ : ∀ i, B.vertexAt i ≠ z)
    (hD : ∀ v, G.degree v ≤ 3)
    (hPerimeter : ∀ i, 2 ≤ G.subgraphDegree B.perimeterEdges (B.vertexAt i))
    (hLabel : B.detourLabel z = B.detourLabel (B.vertexAt a)) :
    Nonempty (B.Approach z a) := by
  classical
  have hReach := ConnectedComponent.exact hLabel
  rw [← B.underlyingOn_detourEdges] at hReach
  obtain ⟨p,hpV,hpE,hp⟩ := G.exists_actual_path_of_reachable B.detourEdges hReach
  refine ⟨⟨p,hpV,?_⟩⟩
  intro i hi
  by_contra hNe
  have hDA := G.actual_path_degree p hpV hpE (B.vertexAt i)
  have hS : z ≠ B.vertexAt i := (hZ i).symm
  have hT : B.vertexAt a ≠ B.vertexAt i := fun e => hNe (B.vertexDistinct e).symm
  simp [hS,hT,hi] at hDA
  have hDis : Disjoint B.perimeterEdges p.edges.toFinset := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨j,hj⟩ := (B.mem_perimeterEdges e).mp he
    exact (B.mem_detourEdges e).mp (hp e (List.mem_toFinset.mp hf)) j hj
  have hSup := G.subgraphDegree_le_degree (B.perimeterEdges ∪ p.edges.toFinset) (B.vertexAt i)
  rw [G.subgraphDegree_union hDis] at hSup
  have hOld := hPerimeter i
  have hSmall := hD (B.vertexAt i)
  omega

theorem Approach.attachment_not_degree_two {z : V} {a : Fin B.length} (p : B.Approach z a)
    (hn : 2 ≤ B.length) (hZ : z ≠ B.vertexAt a)
    (hPerimeter : 2 ≤ G.subgraphDegree B.perimeterEdges (B.vertexAt a)) :
    G.degree (B.vertexAt a) ≠ 2 := by
  classical
  intro h
  have hDA := G.actual_path_degree p.walk p.simple
    (p.walk.edges_nodup_of_vertices_nodup p.simple) (B.vertexAt a)
  simp [hZ,p.walk.end_mem_vertices] at hDA
  have hDis : Disjoint B.perimeterEdges p.walk.edges.toFinset := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨j,hj⟩ := (B.mem_perimeterEdges e).mp he
    exact (B.mem_detourEdges e).mp (p.detour_only B hn e (List.mem_toFinset.mp hf)) j hj
  have hSup := G.subgraphDegree_le_degree (B.perimeterEdges ∪ p.walk.edges.toFinset) (B.vertexAt a)
  rw [G.subgraphDegree_union hDis] at hSup
  omega

end OrderedBoundary
end Flow8.DevosSeed.LinkageObstruction
