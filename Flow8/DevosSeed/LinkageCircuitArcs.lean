import Flow8.DevosSeed.ClaimFiveArcs
import Flow8.DevosSeed.ClaimSeven
import Flow8.DevosSeed.SeriesCuts

/-! The concrete arc decomposition used for unbalanced circuits also holds
for a balanced circuit. Even degree alone provides the alternate path
when a closing edge is removed. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem CircuitOn.exists_open_path_any {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {e : E} (he : e ∈ C)
    (b : Bool) :
    ∃ p : G.ActualWalk (G.vertex e b) (G.vertex e (!b)),
      p.vertices.Nodup ∧ p.edges.Nodup ∧ p.edges.toFinset = C.erase e ∧
      p.vertices.toFinset = X := by
  have hr := G.bridgelessOn_of_evenOn (fun v => hC.even_degrees G v) e he
  obtain ⟨p,hpV,hpE,hp⟩ := G.exists_actual_path_of_reachable (C.erase e) hr
  have he' : e ∉ p.edges := fun hm => Finset.notMem_erase e C (hp e hm)
  have hD := G.circuitOn_insert_closing e p hpV hpE he'
  have hDC : insert e p.edges.toFinset ⊆ C := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact he
    · exact Finset.mem_of_mem_erase (hp f (List.mem_toFinset.mp hf))
  have ⟨hE,hV⟩ := hD.eq_of_subset_circuit G hC hDC
  have hErase : p.edges.toFinset = C.erase e := by
    rw [← hE, Finset.erase_insert (by simpa using he')]
  cases b
  · exact ⟨p,hpV,hpE,hErase,hV⟩
  · let q : G.ActualWalk (G.vertex e true) (G.vertex e (!true)) :=
      p.reversePath.cast rfl (by simp)
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · simpa only [q, Remaining.Data.Walk.vertices_cast, Remaining.Data.Walk.vertices_reversePath,
        List.nodup_reverse] using hpV
    · simpa only [q, Remaining.Data.Walk.edges_cast, Remaining.Data.Walk.edges_reversePath,
        List.nodup_reverse] using hpE
    · simpa only [q, Remaining.Data.Walk.edges_cast, Remaining.Data.Walk.edges_reversePath,
        List.toFinset_reverse] using hErase
    · simpa only [q, Remaining.Data.Walk.vertices_cast, Remaining.Data.Walk.vertices_reversePath,
        List.toFinset_reverse] using hV

theorem CircuitOn.exists_arc_pair_any_first
    {C : Finset E} {X : Finset V} (hC : G.CircuitOn C X)
    {u : V} (hu : u ∈ X) (P : V → Prop) (hPu : ¬ P u)
    (hh : ∃ x ∈ X, P x) :
    ∃ (v : V) (a : G.CircuitArcPair C X u v), v ∈ X ∧ P v ∧
      (∀ x ∈ a.head.vertices, P x → x = v) := by
  obtain ⟨e,he,j,hj⟩ := hC.incident_at G hu
  obtain ⟨p,hpV,hpE,hE,hV⟩ := hC.exists_open_path_any G he j
  let w := p.cast hj rfl
  have hwV : w.vertices.Nodup := by simpa [w] using hpV
  have hwE : w.edges.Nodup := by simpa [w] using hpE
  have hWV : w.vertices.toFinset = X := by simpa [w] using hV
  have hWE : w.edges.toFinset = C.erase e := by simpa [w] using hE
  have hHit : ∃ x ∈ w.vertices, P x := by simpa [← hWV] using hh
  obtain ⟨v,a,b,hPv,hEs,haV,hbV,hU,haP,hTail⟩ := w.exists_split_first P hHit
  have huv : u ≠ v := fun h => hPu (h.symm ▸ hPv)
  have hx : u ∉ b.vertices := by
    have hHead : w.vertices = u :: w.vertices.tail := by
      have aux {s t : V} (q : G.ActualWalk s t) : q.vertices = s :: q.vertices.tail := by
        cases q <;> rfl
      exact aux w
    have hs : u ∉ w.vertices.tail := by
      rw [hHead] at hwV
      exact (List.nodup_cons.mp hwV).1
    exact fun hm => hs ((hTail huv).subset hm)
  let close : G.ActualWalk (G.vertex e (!j)) u :=
    (Remaining.Data.Walk.cons e (!j) (.nil _)).cast rfl (by simpa using hj)
  let q : G.ActualWalk v u := b.append close
  have hqV : q.vertices = b.vertices ++ [u] := by
    simp only [q, close, Remaining.Data.Walk.vertices_append_step_cast]
  have hqE : q.edges = b.edges ++ [e] := by simp [q,close,Remaining.Data.Walk.edges]
  have hDis : List.Disjoint a.edges b.edges := by
    rw [hEs, List.nodup_append'] at hwE
    exact hwE.2.2
  have hNoE : e ∉ w.edges := by
    intro hm
    exact Finset.notMem_erase e C (hWE ▸ List.mem_toFinset.mpr hm)
  have hNodupA : a.edges.Nodup := by rw [hEs, List.nodup_append'] at hwE; exact hwE.1
  have hNodupB : b.edges.Nodup := by rw [hEs, List.nodup_append'] at hwE; exact hwE.2.1
  have hNoA : e ∉ a.edges := fun h => hNoE (hEs.symm ▸ List.mem_append_left _ h)
  have hNoB : e ∉ b.edges := fun h => hNoE (hEs.symm ▸ List.mem_append_right _ h)
  have hvX : v ∈ X := hWV ▸ List.mem_toFinset.mpr (haV.subset a.end_mem_vertices)
  refine ⟨v,⟨a,q,haV.nodup hwV,?_,hNodupA,?_,?_,?_,?_⟩,hvX,hPv,haP⟩
  · rw [hqV,List.nodup_append']
    exact ⟨hbV.nodup hwV,by simp, fun x hx' hy => hx ((List.mem_singleton.mp hy) ▸ hx')⟩
  · rw [hqE,List.nodup_append']
    exact ⟨hNodupB,by simp, fun x hx' hy => hNoB ((List.mem_singleton.mp hy) ▸ hx')⟩
  · rw [hqE, ← List.toFinset_append, ← List.append_assoc, ← hEs, List.toFinset_append, hWE]
    simpa [Finset.union_comm,Finset.singleton_union] using Finset.insert_erase he
  · rw [hqE]
    apply Finset.disjoint_left.mpr
    intro d hdA hdB
    rcases List.mem_append.mp (List.mem_toFinset.mp hdB) with hdB | hdB
    · exact hDis (List.mem_toFinset.mp hdA) hdB
    · exact hNoA ((List.mem_singleton.mp hdB) ▸ List.mem_toFinset.mp hdA)
  · rw [← hWV, hqV]
    ext x
    simp only [Finset.mem_union,List.mem_toFinset,List.mem_append,List.mem_singleton,hU]
    have hxu : x = u → x ∈ a.vertices := fun h => h.symm ▸ a.start_mem_vertices
    tauto

theorem CircuitOn.exists_arc_pair_any
    {C : Finset E} {X : Finset V} (hC : G.CircuitOn C X)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) :
    Nonempty (G.CircuitArcPair C X u v) := by
  obtain ⟨v',a,_,hEq,_⟩ := hC.exists_arc_pair_any_first G hu
    (fun z => z = v) huv ⟨v,hv,rfl⟩
  exact ⟨hEq ▸ a⟩


end Flow8.SignedGraph
