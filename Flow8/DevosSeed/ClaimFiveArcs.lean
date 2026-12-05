import Flow8.DevosSeed.ClaimFiveEven

/-! Cutting a concrete circuit into two arcs, including a two-edge
parallel circuit. The first-hit choice gives one arc covering all cubic
vertices of the circuit. -/

namespace Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} {ends : E → Bool → V}

def reversePath {u v : V} : Walk ends u v → Walk ends v u
  | .nil _ => .nil _
  | .cons e b t =>
    t.reversePath.append ((Walk.cons e (!b) (.nil _)).cast rfl (by simp))

@[simp] theorem edges_reversePath {u v : V} (p : Walk ends u v) :
    p.reversePath.edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons e b t ih => simp [reversePath, edges, ih]

@[simp] theorem vertices_append_step_cast {u v w : V} (e : E) (b : Bool)
    (p : Walk ends u v) (hv : ends e b = v) (hw : ends e (!b) = w) :
    (p.append ((Walk.cons e b (.nil _)).cast hv hw)).vertices = p.vertices ++ [w] := by
  induction p with
  | nil => simp [append, vertices, hv, hw]
  | cons f c t ih => simp only [append, vertices, ih, List.cons_append]

@[simp] theorem vertices_reversePath {u v : V} (p : Walk ends u v) :
    p.reversePath.vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | cons e b t ih =>
    simp [reversePath, vertices_append_step_cast, ih, vertices, List.reverse_cons]

/-- Split any concrete walk at the first vertex satisfying the predicate.
The suffix avoids the initial vertex of a simple walk if the split is
strictly after that initial vertex. -/
theorem exists_split_first {u v : V} (p : Walk ends u v) (P : V → Prop)
    (hh : ∃ x ∈ p.vertices, P x) :
    ∃ (x : V) (a : Walk ends u x) (b : Walk ends x v),
      P x ∧ p.edges = a.edges ++ b.edges ∧
      a.vertices.Sublist p.vertices ∧ b.vertices.Sublist p.vertices ∧
      (∀ y, y ∈ p.vertices ↔ y ∈ a.vertices ∨ y ∈ b.vertices) ∧
      (∀ y ∈ a.vertices, P y → y = x) ∧
      (u ≠ x → b.vertices.Sublist p.vertices.tail) := by
  classical
  induction p with
  | nil u =>
    have hP : P u := by simpa [vertices] using hh
    refine ⟨u,.nil _, .nil _,hP,rfl,List.Sublist.refl _,List.Sublist.refl _,?_,?_,?_⟩
    · intro y
      simp [vertices]
    · intro y hy _
      simpa [vertices] using hy
    · exact fun h => (h rfl).elim
  | @cons e j w t ih =>
    by_cases hu : P (ends e j)
    · refine ⟨ends e j,.nil _,.cons e j t,hu,rfl,?_,List.Sublist.refl _,?_,?_,?_⟩
      · exact List.singleton_sublist.mpr (Walk.cons e j t).start_mem_vertices
      · intro y
        simp only [vertices, List.mem_singleton]
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · exact List.mem_cons_self
          · exact h
      · intro y hy _
        simpa [vertices] using hy
      · exact fun h => (h rfl).elim
    · have hh' : ∃ x ∈ t.vertices, P x := by
        obtain ⟨x,hx,hPx⟩ := hh
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hu hPx).elim
        · exact ⟨x,hx,hPx⟩
      obtain ⟨x,a,b,hPx,hE,ha,hb,hU,haP,_⟩ := ih hh'
      refine ⟨x,.cons e j a,b,hPx,?_,List.Sublist.cons_cons _ ha,List.Sublist.cons _ hb,
        ?_,?_,fun _ => hb⟩
      · simp only [edges,List.cons_append,hE]
      · intro y
        simp only [vertices,List.mem_cons]
        rw [hU]
        tauto
      · intro y hy hPy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (hu hPy).elim
        · exact haP y hy hPy

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem CircuitOn.eq_of_subset_circuit {C D : Finset E} {X Y : Finset V}
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y) (hCD : C ⊆ D) : C = D ∧ X = Y := by
  have hXY : X ⊆ Y := by
    intro v hv
    obtain ⟨e,he,b,hEq⟩ := hC.incident_at G hv
    have h := (G.mem_edgesInside.mp (hD.inside (hCD he))).2
    cases b
    · exact hEq ▸ h.1
    · exact hEq ▸ h.2
  have hEq := hC.vertices_eq_of_degree_le_two_connected G hCD hXY hD.connected
    (fun v hv => le_of_eq (hD.degree v (hXY hv)))
  refine ⟨hCD.antisymm ?_, hEq⟩
  intro e he
  have h := (G.mem_edgesInside.mp (hD.inside he)).2.1
  apply G.endpoint_mem_of_same_subgraphDegree hCD he false
  rw [hD.degree _ h, hC.degree _ (hEq.symm ▸ h)]

theorem CircuitOn.balancedOn_erase {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {e : E} (he : e ∈ C) : G.BalancedOn (C.erase e) := by
  by_contra hn
  obtain ⟨D,Y,hD,hDY,_⟩ := G.exists_unbalanced_circuitOn (C.erase e) hn
  have hEq := (hDY.eq_of_subset_circuit G hC (hD.trans (Finset.erase_subset _ _))).1
  exact (Finset.notMem_erase e C) (hD (hEq.symm ▸ he))

/-- Removing a chosen edge of an unbalanced circuit leaves a spanning
simple path joining the original two ends. -/
theorem CircuitOn.exists_open_path {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hUn : ¬ G.BalancedOn C) {e : E} (he : e ∈ C)
    (b : Bool) :
    ∃ p : G.ActualWalk (G.vertex e b) (G.vertex e (!b)),
      p.vertices.Nodup ∧ p.edges.Nodup ∧ p.edges.toFinset = C.erase e ∧
      p.vertices.toFinset = X := by
  have hr := G.reachable_of_balanced_erase_not_balanced C e hUn (hC.balancedOn_erase G he)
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

structure CircuitArcPair (C : Finset E) (X : Finset V) (u v : V) where
  head : G.ActualWalk u v
  tail : G.ActualWalk v u
  head_vertices : head.vertices.Nodup
  tail_vertices : tail.vertices.Nodup
  head_edges : head.edges.Nodup
  tail_edges : tail.edges.Nodup
  partition : head.edges.toFinset ∪ tail.edges.toFinset = C
  disjoint : Disjoint head.edges.toFinset tail.edges.toFinset
  covers : head.vertices.toFinset ∪ tail.vertices.toFinset = X

/-- Pick an arc pair from a chosen start vertex, with the end at the
first vertex satisfying the supplied predicate. -/
theorem CircuitOn.exists_arc_pair_first
    {C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) (hUn : ¬ G.BalancedOn C)
    {u : V} (hu : u ∈ X) (P : V → Prop) (hPu : ¬ P u)
    (hh : ∃ x ∈ X, P x) :
    ∃ (v : V) (a : G.CircuitArcPair C X u v), v ∈ X ∧ P v ∧
      (∀ x ∈ a.head.vertices, P x → x = v) := by
  obtain ⟨e,he,j,hj⟩ := hC.incident_at G hu
  obtain ⟨p,hpV,hpE,hE,hV⟩ := hC.exists_open_path G hUn he j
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

theorem CircuitOn.exists_arc_pair
    {C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) (hUn : ¬ G.BalancedOn C)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) :
    Nonempty (G.CircuitArcPair C X u v) := by
  obtain ⟨v',a,_,hEq,_⟩ := hC.exists_arc_pair_first G hUn hu
    (fun z => z = v) huv ⟨v,hv,rfl⟩
  exact ⟨hEq ▸ a⟩

theorem CircuitOn.exists_arc_covering_cubic
    {A C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) (hUn : ¬ G.BalancedOn C)
    {u w : V} (hu : u ∈ X) (hw : w ∈ X) (huw : u ≠ w)
    (_hu3 : G.subgraphDegree A u = 3) (hw3 : G.subgraphDegree A w = 3) :
    ∃ (v : V) (a : G.CircuitArcPair C X u v), v ∈ X ∧ u ≠ v ∧
      G.subgraphDegree A v = 3 ∧
      (∀ x ∈ X, G.subgraphDegree A x = 3 → x ∈ a.tail.vertices) := by
  let P (v : V) := u ≠ v ∧ G.subgraphDegree A v = 3
  obtain ⟨v,a,hv,hP,hFirst⟩ := hC.exists_arc_pair_first G hUn hu P
    (fun h => h.1 rfl) ⟨w,hw,huw,hw3⟩
  refine ⟨v,a,hv,hP.1,hP.2,?_⟩
  intro x hx hx3
  by_cases he : u = x
  · exact he ▸ a.tail.end_mem_vertices
  · have h' : x ∈ a.head.vertices.toFinset ∪ a.tail.vertices.toFinset :=
      a.covers.symm ▸ hx
    rcases Finset.mem_union.mp h' with hH | hT
    · have heq := hFirst x (List.mem_toFinset.mp hH) ⟨he,hx3⟩
      exact heq.symm ▸ a.tail.start_mem_vertices
    · exact List.mem_toFinset.mp hT

end Flow8.SignedGraph
