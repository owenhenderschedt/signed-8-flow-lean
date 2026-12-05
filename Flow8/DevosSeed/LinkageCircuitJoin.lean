import Flow8.DevosSeed.LinkageEdgeFan
import Flow8.DevosSeed.LinkageMarkedArc

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- A path which meets a circuit's shore at only a single vertex uses no
edge of that circuit. -/
theorem CircuitOn.path_avoids_of_single_touch
    {A C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) {s t v : V}
    (p : G.ActualWalk s t) (hp : ∀ e ∈ p.edges, e ∈ A)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hOnly : ∀ x ∈ p.vertices, x ∈ X → x = v) :
    ∀ e ∈ p.edges, e ∉ C := by
  intro e he heC
  have h := (G.mem_edgesInside.mp (hC.inside heC)).2
  exact hLoop e (hp e he) ((hOnly _ (p.end_mem_vertices_of_edge he false) h.1).trans
    (hOnly _ (p.end_mem_vertices_of_edge he true) h.2).symm)

/-- At most one of a family of edge-disjoint links can touch a specified
circuit vertex in a subcubic graph. -/
theorem EdgeLinkage.circuit_attachments_injective
    {A C : Finset E} {X S T : Finset V} {k : ℕ}
    (L : G.EdgeLinkage A S T k) (hST : Disjoint S T)
    (hCA : C ⊆ A) (hC : G.CircuitOn C X)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (a : Fin k → V) (ha : ∀ i, a i ∈ X)
    (hv : ∀ i, a i ∈ (L.path i).vertices)
    (hSkip : ∀ i e, e ∈ (L.path i).edges → e ∉ C) :
    Function.Injective a := by
  intro i j hij
  by_contra hn
  have hSt (k : Fin _) : L.source k ≠ L.target k :=
    fun h => (Finset.disjoint_left.mp hST) (L.source_mem k) (h.symm ▸ L.target_mem k)
  obtain ⟨e,he,b,hEb⟩ := (L.path i).exists_incidence_of_mem_vertices_of_ne_nil
    ((L.path i).edges_ne_nil_of_endpoints_ne (hSt i)) (hv i)
  obtain ⟨f,hf,c,hFc⟩ := (L.path j).exists_incidence_of_mem_vertices_of_ne_nil
    ((L.path j).edges_ne_nil_of_endpoints_ne (hSt j)) (hv j)
  have h := G.other_incidence_unique hCA (hC.degree _ (ha i)) (hDeg (a i))
    (L.path_in i e he) (L.path_in j f hf) (hSkip i e he) (hSkip j f hf)
    hEb (hFc.trans hij.symm)
  have hEF : e = f := congrArg Prod.fst h
  exact L.disjoint i j hn e he (hEF.symm ▸ hf)

/-- Four edge-disjoint legs in cyclic order form a concrete circuit in a
subcubic graph. -/
theorem circuit_of_four_walks {A : Finset E} {u v w z : V}
    (p : G.ActualWalk u v) (r : G.ActualWalk v w)
    (q : G.ActualWalk w z) (s : G.ActualWalk z u)
    (hN : p.edges ≠ [] ∨ r.edges ≠ [] ∨ q.edges ≠ [] ∨ s.edges ≠ [])
    (hP : p.edges.Nodup) (hR : r.edges.Nodup) (hQ : q.edges.Nodup) (hS : s.edges.Nodup)
    (hPR : p.edges.Disjoint r.edges) (hPQ : p.edges.Disjoint q.edges)
    (hPS : p.edges.Disjoint s.edges) (hRQ : r.edges.Disjoint q.edges)
    (hRS : r.edges.Disjoint s.edges) (hQS : q.edges.Disjoint s.edges)
    (hA : ∀ e ∈ p.edges ++ r.edges ++ q.edges ++ s.edges, e ∈ A)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧
      ∀ e, e ∈ C ↔ e ∈ p.edges ++ r.edges ++ q.edges ++ s.edges := by
  let t := ((p.append r).append q).append s
  have hSplit : t.edges = p.edges ++ r.edges ++ q.edges ++ s.edges := by
    simp only [t,Remaining.Data.Walk.edges_append]
  have hNe : t.edges ≠ [] := by
    rw [hSplit]
    intro ht
    simp only [List.append_eq_nil_iff] at ht
    rcases ht with ⟨⟨⟨hp,hr⟩,hq⟩,hs⟩
    tauto
  have hTrail : t.edges.Nodup := by
    rw [hSplit]
    simp only [List.nodup_append',List.disjoint_append_left]
    tauto
  have htA : ∀ e ∈ t.edges, e ∈ A := hSplit.symm ▸ hA
  refine ⟨t.edges.toFinset,fun e he => htA e (List.mem_toFinset.mp he),
    t.vertices.toFinset,G.circuitOn_of_nonempty_closed_trail_subcubic t hNe hTrail htA hDeg,?_⟩
  intro e
  simp only [List.mem_toFinset,hSplit]

/-- Two links between two disjoint circuits splice any prescribed pair of
connecting arcs into a new circuit containing both arcs. -/
theorem EdgeLinkage.splice_circuits
    {A C D : Finset E} {X Y S T : Finset V} {k : ℕ}
    (L : G.EdgeLinkage A S T k) (hST : Disjoint S T)
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y) (hXY : Disjoint X Y)
    (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hSkipC : ∀ i e, e ∈ (L.path i).edges → e ∉ C)
    (hSkipD : ∀ i e, e ∈ (L.path i).edges → e ∉ D)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3) {i j : Fin k} (hij : i ≠ j)
    (p : G.ActualWalk (L.source i) (L.source j))
    (q : G.ActualWalk (L.target j) (L.target i))
    (hpE : p.edges.Nodup) (hqE : q.edges.Nodup)
    (hpC : p.edges.toFinset ⊆ C) (hqD : q.edges.toFinset ⊆ D) :
    ∃ B ⊆ A, ∃ Z, G.CircuitOn B Z ∧ p.edges.toFinset ⊆ B ∧ q.edges.toFinset ⊆ B := by
  let r := L.path j
  let s := (L.path i).reversePath
  have hs (e : E) : e ∈ s.edges ↔ e ∈ (L.path i).edges := by simp [s]
  have hp (e : E) (he : e ∈ p.edges) : e ∈ C := hpC (List.mem_toFinset.mpr he)
  have hq (e : E) (he : e ∈ q.edges) : e ∈ D := hqD (List.mem_toFinset.mpr he)
  have hrN : r.edges ≠ [] := by
    apply r.edges_ne_nil_of_endpoints_ne
    intro h
    exact (Finset.disjoint_left.mp hST) (L.source_mem j) (h.symm ▸ L.target_mem j)
  have hCD : Disjoint C D := Finset.disjoint_left.mpr (fun e he hf =>
    (Finset.disjoint_left.mp hXY) (G.mem_edgesInside.mp (hC.inside he)).2.1
      (G.mem_edgesInside.mp (hD.inside hf)).2.1)
  have hPR : p.edges.Disjoint r.edges := fun e hep her => hSkipC j e her (hp e hep)
  have hPQ : p.edges.Disjoint q.edges := fun e hep heq =>
    (Finset.disjoint_left.mp hCD) (hp e hep) (hq e heq)
  have hPS : p.edges.Disjoint s.edges := fun e hep hes => hSkipC i e ((hs e).mp hes) (hp e hep)
  have hRQ : r.edges.Disjoint q.edges := fun e her heq => hSkipD j e her (hq e heq)
  have hRS : r.edges.Disjoint s.edges := fun e her hes => L.disjoint j i hij.symm e her ((hs e).mp hes)
  have hQS : q.edges.Disjoint s.edges := fun e heq hes => hSkipD i e ((hs e).mp hes) (hq e heq)
  have hA : ∀ e ∈ p.edges ++ r.edges ++ q.edges ++ s.edges, e ∈ A := by
    intro e he
    simp only [List.mem_append,or_assoc] at he
    rcases he with he | he | he | he
    · exact hCA (hp e he)
    · exact L.path_in j e he
    · exact hDA (hq e he)
    · exact L.path_in i e ((hs e).mp he)
  obtain ⟨B,hB,Z,hZ,hMem⟩ := G.circuit_of_four_walks p r q s (Or.inr (Or.inl hrN))
    hpE (L.path_nodup j) hqE (by simp [s,L.path_nodup i]) hPR hPQ hPS hRQ hRS hQS hA hDeg
  refine ⟨B,hB,Z,hZ,?_,?_⟩
  · intro e he
    exact (hMem e).mpr (by simp [List.mem_toFinset.mp he])
  · intro e he
    exact (hMem e).mpr (by simp [List.mem_toFinset.mp he])

end Flow8.SignedGraph
