import Flow8.DevosSeed.LLZApproach
import Flow8.DevosSeed.LLZUnmerged
import Flow8.DevosSeed.LLZGap

/-! LLZ Claim 6.5.2. Two clean approaches from the new pair to a
concrete perimeter must land on opposite sides of every old pair. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

private theorem prev_in_arc_of_vertex_not_start {n : ℕ} {a b r : Fin n}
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

private theorem disjoint_vertex_arcs_of_edges {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hDis : ∀ i, ArcEdgeIndex a b i → ¬ ArcEdgeIndex c d i) :
    ∀ i, ArcVertexIndex a b i → ¬ ArcVertexIndex c d i := by
  intro i hi hi'
  rcases hi with hi | rfl
  · rcases hi' with hi' | rfl
    · exact hDis _ hi hi'
    · exact hDis _ (prev_in_arc_of_vertex_not_start (Or.inl hi) had.symm)
        (prev_in_arc_of_vertex_not_start (Or.inr rfl) hcd.symm)
  · exact hDis _ (prev_in_arc_of_vertex_not_start (Or.inr rfl) hab.symm)
      (prev_in_arc_of_vertex_not_start hi' hbc)

variable {V E : Type*} (G : SignedGraph V E)

private theorem reorient_vertices {n : ℕ} (c : Fin n → V) {a b a' b' : Fin n}
    (h : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))
    (p : G.ActualWalk (c a') (c b')) :
    ∃ q : G.ActualWalk (c a) (c b), ∀ v, v ∈ q.vertices ↔ v ∈ p.vertices := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨p,fun _ => Iff.rfl⟩
  · exact ⟨p.reverse,by simp⟩

/-- If the four distinct endpoints do not alternate, the two pairs
can be linked by vertex-disjoint paths on the circle. -/
theorem exists_disjoint_arcs_of_nonalternation {k : ℕ} {T : PairTerminals V k}
    (B : OrderedBoundary G T) {a b c d : Fin B.length}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : InOpenCyclicArc a b c = InOpenCyclicArc a b d) :
    ∃ (p : G.ActualWalk (B.vertexAt a) (B.vertexAt b))
      (q : G.ActualWalk (B.vertexAt c) (B.vertexAt d)),
      (∀ v ∈ p.vertices, ∃ j, B.vertexAt j = v) ∧
      (∀ v ∈ q.vertices, ∃ j, B.vertexAt j = v) ∧
      ∀ v ∈ p.vertices, v ∉ q.vertices := by
  obtain ⟨a',b',c',d',h₁,h₂,hsep⟩ := disjoint_arc_indices_of_nonalternating hab hcd hac had hbc hbd h
  have hVsep : ∀ i, ArcVertexIndex a' b' i → ¬ ArcVertexIndex c' d' i := by
    rcases h₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact disjoint_vertex_arcs_of_edges hab hcd had hbc hbd hsep
    · exact disjoint_vertex_arcs_of_edges hab hcd.symm hac hbd hbc hsep
    · exact disjoint_vertex_arcs_of_edges hab.symm hcd hbd hac had hsep
    · exact disjoint_vertex_arcs_of_edges hab.symm hcd.symm hbc had hac hsep
  obtain ⟨p,_,_,_,hp⟩ := exists_circular_simple_arc G B.vertexAt B.edgeAt B.vertexDistinct B.edgeDistinct B.step a' b'
  obtain ⟨q,_,_,_,hq⟩ := exists_circular_simple_arc G B.vertexAt B.edgeAt B.vertexDistinct B.edgeDistinct B.step c' d'
  obtain ⟨p',hp'⟩ := reorient_vertices G B.vertexAt h₁ p
  obtain ⟨q',hq'⟩ := reorient_vertices G B.vertexAt h₂ q
  refine ⟨p',q',?_,?_,?_⟩
  · intro v hv
    obtain ⟨j,_,hj⟩ := (hp v).mp ((hp' v).mp hv)
    exact ⟨j,hj⟩
  · intro v hv
    obtain ⟨j,_,hj⟩ := (hq v).mp ((hq' v).mp hv)
    exact ⟨j,hj⟩
  · intro v hv hv'
    obtain ⟨j,hj,he⟩ := (hp v).mp ((hp' v).mp hv)
    obtain ⟨j',hj',he'⟩ := (hq v).mp ((hq' v).mp hv')
    have hJe := B.vertexDistinct (he.trans he'.symm)
    exact hVsep j hj (hJe.symm ▸ hj')

namespace PartialPairMinor

variable {G} [Fintype V] [DecidableEq V] [DecidableEq E]
    {A : Finset E} {k : ℕ} {T : PairTerminals V (k + 1)} (M : PartialPairMinor G A T)

/-- Clean approaches from the extra pair separate every old pair.
The two approaches themselves need not be disjoint, which is
important when choosing extreme points of a single component. -/
theorem splits_of_approaches
    (hNo : ¬ HasWeakTwoLinks G A T) (d : Bool)
    {a b : Fin M.boundary.length}
    (pa : M.boundary.Approach (M.owner (T (Fin.last k,d))) a)
    (pb : M.boundary.Approach (M.owner (T (Fin.last k,!d))) b)
    (ha : ∀ t, a ≠ M.boundary.position t) (hb : ∀ t, b ≠ M.boundary.position t) :
    SplitsAllPairs M.boundary.position a b := by
  classical
  intro i hi
  let B := M.boundary
  let c := B.position (i,false)
  let e := B.position (i,true)
  have hcd : c ≠ e := fun he => Bool.false_ne_true (congrArg Prod.snd (B.positionDistinct he))
  have hDisprove (p : M.H.ActualWalk (B.vertexAt a) (B.vertexAt b))
      (q : M.H.ActualWalk (B.vertexAt c) (B.vertexAt e))
      (hRim : ∀ v ∈ q.vertices, ∃ j, B.vertexAt j = v)
      (hDis : ∀ v ∈ p.vertices, v ∉ q.vertices) : False := by
    let P := (pa.walk.append p).append pb.walk.reverse
    let Q : M.H.ActualWalk (M.owner (T (i.castSucc,false))) (M.owner (T (i.castSucc,true))) :=
      q.cast (B.terminalAt (i,false)) (B.terminalAt (i,true))
    have hRoute : ∃ P' : M.H.ActualWalk (M.owner (T (Fin.last k,false)))
          (M.owner (T (Fin.last k,true))), ∀ v, v ∈ P'.vertices ↔ v ∈ P.vertices := by
      cases d
      · exact ⟨P,fun _ => Iff.rfl⟩
      · refine ⟨P.reverse,?_⟩
        intro v
        change v ∈ P.reverse.vertices ↔ v ∈ P.vertices
        rw [Remaining.Data.Walk.vertices_reverse]
        exact List.mem_reverse
    obtain ⟨P',hP'⟩ := hRoute
    apply M.no_vertexDisjointTwoLinks hNo
    refine ⟨Fin.last k,i.castSucc,(Fin.castSucc_lt_last i).ne.symm,
      P',Q,fun _ _ => Finset.mem_univ _,fun _ _ => Finset.mem_univ _,?_⟩
    intro v hv hv'
    have hv := (hP' v).mp hv
    have hQe : Q.vertices = q.vertices := Remaining.Data.Walk.vertices_cast q
      (B.terminalAt (i,false)) (B.terminalAt (i,true))
    have hQ : v ∈ q.vertices := hQe ▸ hv'
    obtain ⟨j,hj⟩ := hRim v hQ
    rcases (Remaining.Data.Walk.mem_vertices_append (pa.walk.append p) pb.walk.reverse v).mp hv
      with hv | hv
    · rcases (Remaining.Data.Walk.mem_vertices_append pa.walk p v).mp hv with hv | hv
      · have eq := pa.hit j (hj.symm ▸ hv)
        apply hDis v _ hQ
        rw [← hj,eq]
        exact p.start_mem_vertices
      · exact hDis v hv hQ
    · have hm : v ∈ pb.walk.vertices := by simpa using hv
      have eq := pb.hit j (hj.symm ▸ hm)
      apply hDis v _ hQ
      rw [← hj,eq]
      exact p.end_mem_vertices

  by_cases hab : a = b
  · have hOld (j : Fin B.length) (hn : a ≠ j) : B.vertexAt j ≠ B.vertexAt a :=
      fun he => hn (B.vertexDistinct he).symm
    obtain ⟨q,hq,hIsRim⟩ := exists_circle_arc_in_perimeter_avoiding_vertex M.H
      B.vertexAt B.edgeAt B.vertexDistinct B.edgeDistinct B.step hcd (hOld c (ha _)) (hOld e (ha _))
    let p : M.H.ActualWalk (B.vertexAt a) (B.vertexAt b) :=
      (Remaining.Data.Walk.nil (B.vertexAt a)).cast rfl (congrArg B.vertexAt hab)
    exact hDisprove p q hIsRim (fun v hv h => hq ((by simpa [p,vertices] using hv : v = B.vertexAt a) ▸ h))
  · obtain ⟨p,q,_,hq,hDis⟩ := exists_disjoint_arcs_of_nonalternation M.H B hab hcd
      (ha _) (ha _) (hb _) (hb _) hi
    exact hDisprove p q hq hDis

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction
