import Flow8.DevosSeed.LinkageCircuitArcs
import Flow8.DevosSeed.StructureInterval

/-! Every concrete incidence circuit has an exact finite circular
indexing. The construction includes one-edge loops and parallel
two-edge circuits. -/

namespace Flow8.Remaining.Data.Walk

variable {V E : Type*} {ends : E → Bool → V}

theorem length_vertices_eq_length_edges_succ {u v : V} (p : Walk ends u v) :
    p.vertices.length = p.edges.length + 1 := by
  induction p with
  | nil => rfl
  | cons e b t ih => simp [vertices,edges,ih,Nat.add_assoc]

@[simp] theorem vertices_getElem_zero {u v : V} (p : Walk ends u v) :
    p.vertices[0]'(by rw [p.length_vertices_eq_length_edges_succ]; omega) = u := by
  cases p <;> rfl

@[simp] theorem vertices_getElem_length_edges {u v : V} (p : Walk ends u v) :
    p.vertices[p.edges.length]'(by rw [p.length_vertices_eq_length_edges_succ]; omega) = v := by
  induction p with
  | nil => rfl
  | cons e b t ih => simpa only [vertices,edges,List.length_cons,List.getElem_cons_succ] using ih

theorem exists_getElem_edge_orientation {u v : V} (p : Walk ends u v)
    (j : ℕ) (hj : j < p.edges.length) :
    ∃ b : Bool, ends (p.edges[j]'hj) b =
        p.vertices[j]'(by rw [p.length_vertices_eq_length_edges_succ]; omega) ∧
      ends (p.edges[j]'hj) (!b) =
        p.vertices[j+1]'(by rw [p.length_vertices_eq_length_edges_succ]; omega) := by
  induction p generalizing j with
  | nil => simp [edges] at hj
  | @cons e b v q ih =>
    cases j with
    | zero =>
      refine ⟨b,rfl,?_⟩
      simp only [edges,vertices,List.getElem_cons_zero,List.getElem_cons_succ,vertices_getElem_zero]
    | succ j =>
      simpa only [edges,vertices,List.length_cons,List.getElem_cons_succ,Nat.succ_eq_add_one] using
        ih j (by simp only [edges,List.length_cons] at hj; omega)

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- An exact cyclic enumeration of the original vertex and edge sets. -/
structure IndexedCircuitOn (C : Finset E) (X : Finset V) where
  length : ℕ
  vertexAt : Fin length → V
  edgeAt : Fin length → E
  vertexDistinct : Function.Injective vertexAt
  edgeDistinct : Function.Injective edgeAt
  vertices_exact : ∀ v, v ∈ X ↔ ∃ i, vertexAt i = v
  edges_exact : ∀ e, e ∈ C ↔ ∃ i, edgeAt i = e
  step : ∀ i, ∃ b : Bool,
    G.vertex (edgeAt i) b = vertexAt i ∧ G.vertex (edgeAt i) (!b) = vertexAt (next i)

theorem CircuitOn.exists_indexedCircuitOn {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) : Nonempty (G.IndexedCircuitOn C X) := by
  classical
  obtain ⟨v,hv⟩ := hC.nonempty
  obtain ⟨e,he,_,_⟩ := hC.incident_at G hv
  obtain ⟨p,hpV,hpE,hPE,hPV⟩ := hC.exists_open_path_any G he false
  let q : G.ActualWalk (G.vertex e false) (G.vertex e true) :=
    p.cast rfl (by simp)
  let s : G.ActualWalk (G.vertex e true) (G.vertex e false) :=
    (Remaining.Data.Walk.cons e true (.nil _)).cast rfl (by simp)
  let w := q.append s
  let n := q.vertices.length
  have hWV : w.vertices = q.vertices ++ [G.vertex e false] := by
    simp only [w,s,Remaining.Data.Walk.vertices_append_step_cast]
  have hWE : w.edges = q.edges ++ [e] := by simp [w,s,Remaining.Data.Walk.edges]
  have hn : w.edges.length = n := by
    change w.edges.length = q.vertices.length
    rw [hWE,List.length_append,q.length_vertices_eq_length_edges_succ]
    rfl
  let c (i : Fin n) := q.vertices[i.val]'i.isLt
  let ea (i : Fin n) := w.edges[i.val]'(hn.symm ▸ i.isLt)
  have hChron : q.vertices.toFinset = X := by simpa [q] using hPV
  have hPathE : q.edges.toFinset = C.erase e := by simpa [q] using hPE
  have hEN : e ∉ q.edges := fun h => Finset.notMem_erase e C (hPathE ▸ List.mem_toFinset.mpr h)
  have hFullE : w.edges.toFinset = C := by
    rw [hWE,List.toFinset_append,hPathE]
    simpa [Finset.union_comm,Finset.singleton_union] using Finset.insert_erase he
  have hTrail : w.edges.Nodup := by
    rw [hWE,List.nodup_append']
    refine ⟨by simpa [q] using hpE,by simp,?_⟩
    intro f hf hf'
    exact hEN ((List.mem_singleton.mp hf') ▸ hf)
  have hPathN : q.vertices.Nodup := by simpa [q] using hpV
  have hGet (i : ℕ) (hi : i < n) :
      w.vertices[i]'(by rw [w.length_vertices_eq_length_edges_succ,hn]; omega) = c ⟨i,hi⟩ := by
    simp only [hWV,c,List.getElem_append_left hi]
  have hClose : w.vertices[n]'(by rw [w.length_vertices_eq_length_edges_succ,hn]; omega) =
      G.vertex e false := by
    simpa only [hn] using w.vertices_getElem_length_edges
  refine ⟨⟨n,c,ea,?_,?_,?_,?_,?_⟩⟩
  · exact List.nodup_iff_injective_getElem.mp hPathN
  · intro i j hi
    apply Fin.ext
    have hEq := List.nodup_iff_injective_getElem.mp hTrail
      (a₁ := ⟨i.val, hn.symm ▸ i.isLt⟩) (a₂ := ⟨j.val, hn.symm ▸ j.isLt⟩) hi
    exact congrArg (fun (a : Fin w.edges.length) => a.val) hEq
  · intro u
    rw [← hChron,List.mem_toFinset,List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,hEq⟩
      exact ⟨⟨i,hi⟩,hEq⟩
    · rintro ⟨i,he⟩
      exact ⟨i.val,i.isLt,he⟩
  · intro f
    rw [← hFullE,List.mem_toFinset,List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,hEq⟩
      exact ⟨⟨i,hn ▸ hi⟩,hEq⟩
    · rintro ⟨i,he⟩
      exact ⟨i.val,hn.symm ▸ i.isLt,he⟩
  · intro i
    obtain ⟨b,he₀,he₁⟩ := w.exists_getElem_edge_orientation i.val (hn.symm ▸ i.isLt)
    refine ⟨b,he₀.trans (hGet i.val i.isLt),?_⟩
    by_cases hLast : i.val + 1 = n
    · have hIndex : (next i).val = 0 := by simp [next,hLast]
      have hc₀ : c (next i) = G.vertex e false := by
        simp only [c,hIndex,Remaining.Data.Walk.vertices_getElem_zero]
      have hEq : w.vertices[i.val+1]'(by rw [w.length_vertices_eq_length_edges_succ,hn]; omega) =
          G.vertex e false := by
        simpa only [hLast] using hClose
      exact he₁.trans (hEq.trans hc₀.symm)
    · have hIndex : (next i).val = i.val + 1 := by simp [next,hLast]
      have hLt : i.val + 1 < n := by have := i.isLt; omega
      have hNeq : (⟨i.val + 1,hLt⟩ : Fin n) = next i := Fin.ext hIndex.symm
      exact he₁.trans (hNeq ▸ hGet (i.val + 1) hLt)

end Flow8.SignedGraph
