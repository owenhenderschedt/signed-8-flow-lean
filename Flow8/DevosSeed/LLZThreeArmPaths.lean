import Flow8.DevosSeed.LLZLastOnBoundary
import Flow8.DevosSeed.LinkageWalkTransport

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk
open SimpleGraph
set_option linter.unusedSectionVars false

variable {V E : Type*} {G : SignedGraph V E} {k : ℕ} {T : PairTerminals V k}

namespace OrderedBoundary

variable (B : OrderedBoundary G T) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A concrete simple path on the currently selected perimeter. -/
structure RimPath (a b : Fin B.length) where
  walk : G.ActualWalk (B.vertexAt a) (B.vertexAt b)
  simple : walk.vertices.Nodup
  rim_edges : ∀ e ∈ walk.edges, e ∈ B.perimeterEdges
  rim_vertices : ∀ v ∈ walk.vertices, ∃ i, B.vertexAt i = v

theorem exists_rimPath_arc (a b : Fin B.length) :
    ∃ p : B.RimPath a b, ∀ v, v ∈ p.walk.vertices ↔
      ∃ i, ArcVertexIndex a b i ∧ B.vertexAt i = v := by
  obtain ⟨p,hp,_,hE,hV⟩ := exists_circular_simple_arc G B.vertexAt B.edgeAt
    B.vertexDistinct B.edgeDistinct B.step a b
  exact ⟨⟨p,hp,fun e he => by
    obtain ⟨j,_,rfl⟩ := (hE e).mp he
    exact (B.mem_perimeterEdges _).mpr ⟨j,rfl⟩,
    fun v hv => by obtain ⟨i,_,hi⟩ := (hV v).mp hv; exact ⟨i,hi⟩⟩,hV⟩

def RimPath.reverse {a b : Fin B.length} (p : B.RimPath a b) : B.RimPath b a :=
  ⟨p.walk.reverse,by simpa using p.simple,fun e he => p.rim_edges e (by simpa using he),
    fun v hv => p.rim_vertices v (by simpa using hv)⟩

theorem exists_rimPath_avoiding_index {a b c : Fin B.length} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : B.RimPath a b, B.vertexAt c ∉ p.walk.vertices := by
  have h₁ : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h₂ : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h₃ : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  by_cases h : ArcVertexIndex a b c
  · obtain ⟨p,hp⟩ := B.exists_rimPath_arc b a
    refine ⟨p.reverse B,fun hv => ?_⟩
    obtain ⟨i,hi,he⟩ := (hp _).mp (by simpa [RimPath.reverse] using hv)
    have hi' : ArcVertexIndex b a c := B.vertexDistinct he ▸ hi
    have hc : ¬ ArcVertexIndex b a c := by
      by_cases hh : a.val ≤ b.val
      · have hh' : ¬ b.val ≤ a.val := by omega
        simp [ArcVertexIndex,ArcEdgeIndex,hh,hh',hbc.symm,hac.symm] at h ⊢
        omega
      · have hh' : b.val ≤ a.val := by omega
        simp [ArcVertexIndex,ArcEdgeIndex,hh,hh',hbc.symm,hac.symm] at h ⊢
        omega
    exact hc hi'
  · obtain ⟨p,hp⟩ := B.exists_rimPath_arc a b
    refine ⟨p,fun hv => ?_⟩
    obtain ⟨i,hi,he⟩ := (hp _).mp hv
    exact h (B.vertexDistinct he ▸ hi)

private theorem prev_arc_vertex {n : ℕ} {a b r : Fin n}
    (h : ArcVertexIndex a b r) (hn : r ≠ a) : ArcEdgeIndex a b (prev r) := by
  have hr := r.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hne : r.val ≠ a.val := fun e => hn (Fin.ext e)
  rcases h with h | h
  · by_cases h0 : r.val = 0 <;> by_cases hAB : a.val ≤ b.val <;>
      simp [ArcEdgeIndex,prev,h0,hAB] at h ⊢ <;> omega
  · have hh := congrArg Fin.val h
    by_cases h0 : r.val = 0 <;> by_cases hAB : a.val ≤ b.val <;>
      simp [ArcEdgeIndex,prev,h0,hAB] <;> omega

private theorem disjoint_vertices_of_arc_edges {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hDis : ∀ i, ArcEdgeIndex a b i → ¬ ArcEdgeIndex c d i) :
    ∀ i, ArcVertexIndex a b i → ¬ ArcVertexIndex c d i := by
  intro i hi hi'
  rcases hi with hi | rfl
  · rcases hi' with hi' | rfl
    · exact hDis _ hi hi'
    · exact hDis _ (prev_arc_vertex (Or.inl hi) had.symm)
        (prev_arc_vertex (Or.inr rfl) hcd.symm)
  · exact hDis _ (prev_arc_vertex (Or.inr rfl) hab.symm)
      (prev_arc_vertex hi' hbc)

private theorem reverse_rim_if_needed {a b a' b' : Fin B.length}
    (h : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) (p : B.RimPath a' b') :
    ∃ q : B.RimPath a b, ∀ v, v ∈ q.walk.vertices ↔ v ∈ p.walk.vertices := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨p,fun _ => Iff.rfl⟩
  · exact ⟨p.reverse B,by simp [RimPath.reverse]⟩

/-- Nonsplitting pairs can be routed on the perimeter with simple,
vertex-disjoint paths and exact concrete edge support. -/
theorem exists_disjoint_rimPaths_of_nonalternation {a b c d : Fin B.length}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : InOpenCyclicArc a b c = InOpenCyclicArc a b d) :
    ∃ (p : B.RimPath a b) (q : B.RimPath c d),
      ∀ v ∈ p.walk.vertices, v ∉ q.walk.vertices := by
  obtain ⟨a',b',c',d',h₁,h₂,hsep⟩ := disjoint_arc_indices_of_nonalternating hab hcd hac had hbc hbd h
  have hVsep : ∀ i, ArcVertexIndex a' b' i → ¬ ArcVertexIndex c' d' i := by
    rcases h₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact disjoint_vertices_of_arc_edges hab hcd had hbc hbd hsep
    · exact disjoint_vertices_of_arc_edges hab hcd.symm hac hbd hbc hsep
    · exact disjoint_vertices_of_arc_edges hab.symm hcd hbd hac had hsep
    · exact disjoint_vertices_of_arc_edges hab.symm hcd.symm hbc had hac hsep
  obtain ⟨p,hp⟩ := B.exists_rimPath_arc a' b'
  obtain ⟨q,hq⟩ := B.exists_rimPath_arc c' d'
  obtain ⟨p',hp'⟩ := B.reverse_rim_if_needed h₁ p
  obtain ⟨q',hq'⟩ := B.reverse_rim_if_needed h₂ q
  refine ⟨p',q',fun v hv hv' => ?_⟩
  obtain ⟨i,hi,he⟩ := (hp v).mp ((hp' v).mp hv)
  obtain ⟨i',hi',he'⟩ := (hq v).mp ((hq' v).mp hv')
  exact hVsep i hi ((B.vertexDistinct (he.trans he'.symm)).symm ▸ hi')

/-- A concrete path avoiding every perimeter edge. Its only perimeter
vertices are its displayed endpoints. -/
structure DetourPath (a b : Fin B.length) where
  walk : G.ActualWalk (B.vertexAt a) (B.vertexAt b)
  simple : walk.vertices.Nodup
  edges_detour : ∀ e ∈ walk.edges, e ∈ B.detourEdges
  hit : ∀ i, B.vertexAt i ∈ walk.vertices → i = a ∨ i = b

theorem exists_detourPath_of_label {a b : Fin B.length}
    (hD : ∀ v, G.degree v ≤ 3)
    (hPerimeter : ∀ i, 2 ≤ G.subgraphDegree B.perimeterEdges (B.vertexAt i))
    (hLabel : B.detourLabel (B.vertexAt a) = B.detourLabel (B.vertexAt b)) :
    Nonempty (B.DetourPath a b) := by
  classical
  have hReach := ConnectedComponent.exact hLabel
  rw [← B.underlyingOn_detourEdges] at hReach
  obtain ⟨p,hpV,hpE,hp⟩ := G.exists_actual_path_of_reachable B.detourEdges hReach
  refine ⟨⟨p,hpV,hp,?_⟩⟩
  intro i hi
  by_contra! hNe
  have hDA := G.actual_path_degree p hpV hpE (B.vertexAt i)
  have hS : B.vertexAt a ≠ B.vertexAt i := fun e => hNe.1 (B.vertexDistinct e).symm
  have hT : B.vertexAt b ≠ B.vertexAt i := fun e => hNe.2 (B.vertexDistinct e).symm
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

theorem DetourPath.ne_degree_two_right {a b : Fin B.length} (p : B.DetourPath a b)
    (hab : a ≠ b) (hPerimeter : 2 ≤ G.subgraphDegree B.perimeterEdges (B.vertexAt b)) :
    G.degree (B.vertexAt b) ≠ 2 := by
  classical
  intro h
  have hd := G.actual_path_degree p.walk p.simple
    (p.walk.edges_nodup_of_vertices_nodup p.simple) (B.vertexAt b)
  have hNe : B.vertexAt a ≠ B.vertexAt b := fun h => hab (B.vertexDistinct h)
  simp [hNe,p.walk.end_mem_vertices] at hd
  have hDis : Disjoint B.perimeterEdges p.walk.edges.toFinset := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨j,hj⟩ := (B.mem_perimeterEdges e).mp he
    exact (B.mem_detourEdges e).mp (p.edges_detour e (List.mem_toFinset.mp hf)) j hj
  have hSup := G.subgraphDegree_le_degree (B.perimeterEdges ∪ p.walk.edges.toFinset) (B.vertexAt b)
  rw [G.subgraphDegree_union hDis] at hSup
  omega

/-- A boundary vertex of degree three in a subcubic graph has a genuine
detour edge and its detour component has another perimeter attachment. -/
theorem exists_second_attachment_at_cubic (hTwo : Linkage.TwoConnected G.underlying)
    (hD : ∀ v, G.degree v ≤ 3)
    (hRim : ∀ i, G.subgraphDegree B.perimeterEdges (B.vertexAt i) = 2)
    (hn : 2 ≤ B.length)
    (a : Fin B.length) (h₃ : G.degree (B.vertexAt a) = 3) :
    ∃ b, b ≠ a ∧ B.detourLabel (B.vertexAt a) = B.detourLabel (B.vertexAt b) := by
  classical
  let v := B.vertexAt a
  have h₃' : G.subgraphDegree (Finset.univ : Finset E) v = 3 := by simpa [v] using h₃
  obtain ⟨e,_,heR,b,hb⟩ := G.extra_edge_at_circuit_vertex (Finset.subset_univ B.perimeterEdges)
    (hRim a) h₃'
  let w := G.vertex e (!b)
  have heD : e ∈ B.detourEdges := (B.mem_detourEdges e).mpr (fun i h =>
    heR ((B.mem_perimeterEdges e).mpr ⟨i,h⟩))
  have hne : w ≠ v := by
    intro hh
    have hDis : Disjoint B.perimeterEdges ({e} : Finset E) := by simpa using heR
    have hDeg := G.subgraphDegree_le_degree (B.perimeterEdges ∪ {e}) v
    rw [G.subgraphDegree_union hDis,hRim a,G.single_subgraphDegree] at hDeg
    change G.vertex e (!b) = B.vertexAt a at hh
    cases hBit : b
    · simp only [hBit,Bool.not_false] at hb hh
      simp [v,hb,hh,h₃] at hDeg
    · simp only [hBit,Bool.not_true] at hb hh
      simp [v,hb,hh,h₃] at hDeg
  have hLabel : B.detourLabel v = B.detourLabel w := by
    apply ConnectedComponent.sound
    rw [← B.underlyingOn_detourEdges]
    change (G.underlyingOn (↑B.detourEdges : Set E)).Reachable (B.vertexAt a) (G.vertex e (!b))
    rw [← hb]
    exact G.reachable_step_of_mem B.detourEdges e heD b
  by_cases hExist : ∃ i, B.vertexAt i = w
  · obtain ⟨i,hi⟩ := hExist
    exact ⟨i,fun hh => hne (hi.symm.trans (congrArg B.vertexAt hh)),hLabel.trans (congrArg B.detourLabel hi.symm)⟩
  · have hOut (i : Fin B.length) : B.vertexAt i ≠ w := fun h => hExist ⟨i,h⟩
    obtain ⟨c,d,hcd,hc,hd⟩ := B.two_attachments hTwo hn hOut
    by_cases hcA : c = a
    · exact ⟨d,fun h => hcd (hcA.trans h.symm),hLabel.trans hd.symm⟩
    · exact ⟨c,hcA,hLabel.trans hc.symm⟩

end OrderedBoundary
end Flow8.DevosSeed.LinkageObstruction
