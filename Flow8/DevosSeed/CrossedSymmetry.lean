import Flow8.DevosSeed.CrossedDetour

/-! Dihedral relabeling that keeps the two diagonal types distinct.
It turns the first-side proof of Claim 11 into the assertion for all
four perimeter arcs. -/

namespace Flow8.SignedGraph.CrossedCore

open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (K : G.CrossedCore A)

private def rot (i : Fin 4) : Fin 4 := i + 2
private theorem rot_inv : ∀ i, rot (rot i) = i := by decide
private theorem rot_inj : Function.Injective rot := Function.LeftInverse.injective rot_inv
private theorem rot_step : ∀ i, rot i + 1 = rot (i+1) := by decide

/-- Rotate the perimeter labels by two positions. -/
def rotateTwo : G.CrossedCore A := by
  let V' (i : Fin 4) := K.corner (rot i)
  let arc' (i : Fin 4) : G.ActualWalk (V' i) (V' (i+1)) :=
    (K.arc (rot i)).cast rfl (congrArg K.corner (rot_step i))
  refine {
    corner := V'
    corner_injective := K.corner_injective.comp rot_inj
    arc := arc'
    arc_nodup := ?_
    arc_positive := ?_
    corner_on_arc := ?_
    different_arcs_meet_at_corner := ?_
    perimeterEdges := K.perimeterEdges
    perimeterVertices := K.perimeterVertices
    perimeter_circuit := K.perimeter_circuit
    perimeter_subset := K.perimeter_subset
    perimeter_eq_edges := ?_
    perimeter_eq_vertices := ?_
    interior := K.interior
    interior_outside := K.interior_outside
    interior_degree_two := K.interior_degree_two
    close := K.close
    close_bit := !K.close_bit
    close_in := K.close_in
    close_start := K.close_end
    close_end := ?_
    diagonal := K.diagonal.reverse
    diagonal_vertices := ?_
    diagonal_in := ?_
    second_negative := K.second_negative
    negatives_distinct := K.negatives_distinct
    second_on_diagonal := ?_
    negatives := K.negatives }
  · intro i
    simpa [arc'] using K.arc_nodup (rot i)
  · intro i e he
    exact K.arc_positive (rot i) e (by simpa [arc'] using he)
  · intro i j hj
    rcases K.corner_on_arc (rot i) (rot j) (by simpa [V',arc'] using hj) with h|h
    · exact Or.inl (rot_inj h)
    · exact Or.inr (rot_inj (h.trans (rot_step i)))
  · intro i j hn v hi hj
    have hn' : rot i ≠ rot j := fun he => hn (rot_inj he)
    obtain ⟨k,h⟩ := K.different_arcs_meet_at_corner hn' v
      (by simpa [arc'] using hi) (by simpa [arc'] using hj)
    exact ⟨rot k, by simpa [V',rot_inv] using h⟩
  · intro e
    rw [K.perimeter_eq_edges]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨rot i, ?_⟩
      change e ∈ (arc' (rot i)).edges
      have h_eq : (K.arc (rot (rot i))).edges = (K.arc i).edges :=
        congrArg (fun j => (K.arc j).edges) (rot_inv i)
      simpa only [arc',Walk.edges_cast,h_eq] using hi
    · rintro ⟨i,hi⟩
      exact ⟨rot i,by simpa [arc'] using hi⟩
  · intro v
    rw [K.perimeter_eq_vertices]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨rot i, ?_⟩
      change v ∈ (arc' (rot i)).vertices
      have h_eq : (K.arc (rot (rot i))).vertices = (K.arc i).vertices :=
        congrArg (fun j => (K.arc j).vertices) (rot_inv i)
      simpa only [arc',Walk.vertices_cast,h_eq] using hi
    · rintro ⟨i,hi⟩
      exact ⟨rot i,by simpa [arc'] using hi⟩
  · simpa [V',rot] using K.close_start
  · simp [Walk.vertices_reverse,K.diagonal_vertices,V',rot,List.reverse_cons]
  · intro e he
    have h : e ∈ K.diagonal.reverse.edges := he
    rw [Walk.edges_reverse,List.mem_reverse] at h
    exact K.diagonal_in e h
  · change K.second_negative ∈ K.diagonal.reverse.edges
    rw [Walk.edges_reverse,List.mem_reverse]
    exact K.second_on_diagonal

private def refV (i : Fin 4) : Fin 4 :=
  if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 2 else 1

private def refA (i : Fin 4) : Fin 4 :=
  if i = 0 then 3 else if i = 1 then 2 else if i = 2 then 1 else 0

private theorem refV_inv : ∀ i, refV (refV i) = i := by decide
private theorem refA_inv : ∀ i, refA (refA i) = i := by decide
private theorem refV_inj : Function.Injective refV := Function.LeftInverse.injective refV_inv
private theorem refA_inj : Function.Injective refA := Function.LeftInverse.injective refA_inv
private theorem ref_start : ∀ i, refA i + 1 = refV i := by decide
private theorem ref_end : ∀ i, refA i = refV (i+1) := by decide

/-- Reflect the layout, retaining the same endpoints of the first
diagonal and reversing the second diagonal and all perimeter arcs. -/
def reflect : G.CrossedCore A := by
  let V' (i : Fin 4) := K.corner (refV i)
  let arc' (i : Fin 4) : G.ActualWalk (V' i) (V' (i+1)) :=
    (K.arc (refA i)).reverse.cast (congrArg K.corner (ref_start i)) (congrArg K.corner (ref_end i))
  refine {
    corner := V'
    corner_injective := K.corner_injective.comp refV_inj
    arc := arc'
    arc_nodup := ?_
    arc_positive := ?_
    corner_on_arc := ?_
    different_arcs_meet_at_corner := ?_
    perimeterEdges := K.perimeterEdges
    perimeterVertices := K.perimeterVertices
    perimeter_circuit := K.perimeter_circuit
    perimeter_subset := K.perimeter_subset
    perimeter_eq_edges := ?_
    perimeter_eq_vertices := ?_
    interior := K.interior
    interior_outside := K.interior_outside
    interior_degree_two := K.interior_degree_two
    close := K.close
    close_bit := K.close_bit
    close_in := K.close_in
    close_start := K.close_start
    close_end := K.close_end
    diagonal := K.diagonal.reverse
    diagonal_vertices := ?_
    diagonal_in := ?_
    second_negative := K.second_negative
    negatives_distinct := K.negatives_distinct
    second_on_diagonal := ?_
    negatives := K.negatives }
  · intro i
    simpa [arc'] using K.arc_nodup (refA i)
  · intro i e he
    exact K.arc_positive (refA i) e (by simpa [arc'] using he)
  · intro i j hj
    rcases K.corner_on_arc (refA i) (refV j) (by simpa [V',arc'] using hj) with h|h
    · exact Or.inr (refV_inj (h.trans (ref_end i)))
    · exact Or.inl (refV_inj (h.trans (ref_start i)))
  · intro i j hn v hi hj
    have hn' : refA i ≠ refA j := fun he => hn (refA_inj he)
    obtain ⟨k,h⟩ := K.different_arcs_meet_at_corner hn' v
      (by simpa [arc'] using hi) (by simpa [arc'] using hj)
    exact ⟨refV k, by simpa [V',refV_inv] using h⟩
  · intro e
    rw [K.perimeter_eq_edges]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨refA i, ?_⟩
      change e ∈ (arc' (refA i)).edges
      have h_eq : (K.arc (refA (refA i))).edges = (K.arc i).edges :=
        congrArg (fun j => (K.arc j).edges) (refA_inv i)
      simpa only [arc',Walk.edges_cast,Walk.edges_reverse,List.mem_reverse,h_eq] using hi
    · rintro ⟨i,hi⟩
      exact ⟨refA i,by simpa [arc'] using hi⟩
  · intro v
    rw [K.perimeter_eq_vertices]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨refA i, ?_⟩
      change v ∈ (arc' (refA i)).vertices
      have h_eq : (K.arc (refA (refA i))).vertices = (K.arc i).vertices :=
        congrArg (fun j => (K.arc j).vertices) (refA_inv i)
      simpa only [arc',Walk.vertices_cast,Walk.vertices_reverse,List.mem_reverse,h_eq] using hi
    · rintro ⟨i,hi⟩
      exact ⟨refA i,by simpa [arc'] using hi⟩
  · simp [Walk.vertices_reverse,K.diagonal_vertices,V',refV,List.reverse_cons]
  · intro e he
    have h : e ∈ K.diagonal.reverse.edges := he
    rw [Walk.edges_reverse,List.mem_reverse] at h
    exact K.diagonal_in e h
  · change K.second_negative ∈ K.diagonal.reverse.edges
    rw [Walk.edges_reverse,List.mem_reverse]
    exact K.second_on_diagonal

/-- Claim 11 in its symmetric form. A positive side edge joining two
consecutive corners gives the forbidden removable chord. -/
theorem no_positive_side_edge
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (k : Fin 4) (e : E) (i : Bool) (he : e ∈ A) (hPos : ¬ G.negative e)
    (h0 : G.vertex e i = K.corner k) (h1 : G.vertex e (!i) = K.corner (k+1)) : False := by
  fin_cases k
  · exact K.no_positive_first_side_edge bad e i he hPos h0 h1
  · have h0' : G.vertex e (!(!i)) = K.corner 1 := by
      rw [Bool.not_not]
      exact h0
    exact K.rotateTwo.reflect.no_positive_first_side_edge bad e (!i) he hPos h1 h0' 
  · exact K.rotateTwo.no_positive_first_side_edge bad e i he hPos h0 h1
  · have h0' : G.vertex e (!(!i)) = K.corner 3 := by
      rw [Bool.not_not]
      exact h0
    exact K.reflect.no_positive_first_side_edge bad e (!i) he hPos h1 h0' 

/-- Every one of the four perimeter arcs has an interior vertex. -/
theorem exists_arc_interior (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (k : Fin 4) : ∃ v, K.ArcInterior k v := by
  have hn : k ≠ k + 1 := (by decide : ∀ i : Fin 4, i ≠ i+1) k
  obtain ⟨e,he,b,h0,hv,hne⟩ := (K.arc k).exists_head_neighbor (K.arc_nodup k)
    (fun h => hn (K.corner_injective h))
  have hPi := K.arc_positive k e he
  exact ⟨_,hv,hne,fun h1 => K.no_positive_side_edge bad k e b hPi.1 hPi.2 h0 h1⟩


theorem arcInterior_rotateTwo_iff (i : Fin 4) (v : V) :
    K.rotateTwo.ArcInterior i v ↔ K.ArcInterior (i + 2) v := by
  change (v ∈ ((K.arc (rot i)).cast rfl (congrArg K.corner (rot_step i))).vertices ∧
    v ≠ K.corner (rot i) ∧ v ≠ K.corner (rot (i+1))) ↔
      (v ∈ (K.arc (rot i)).vertices ∧ v ≠ K.corner (rot i) ∧ v ≠ K.corner (rot i + 1))
  simp only [Walk.vertices_cast,rot_step]

theorem arcInterior_reflect_iff (i : Fin 4) (v : V) :
    K.reflect.ArcInterior i v ↔ K.ArcInterior (3 - i) v := by
  have h : refA i = 3 - i := (by decide : ∀ j : Fin 4, refA j = 3-j) i
  change (v ∈ ((K.arc (refA i)).reverse.cast (congrArg K.corner (ref_start i))
    (congrArg K.corner (ref_end i))).vertices ∧
    v ≠ K.corner (refV i) ∧ v ≠ K.corner (refV (i+1))) ↔ _
  rw [Walk.vertices_cast,Walk.vertices_reverse,List.mem_reverse, ← ref_start i, ← ref_end i, ← h]
  simp only [ArcInterior, and_comm (a := v ≠ K.corner (refA i + 1))]

/-- The four relabelings which preserve the two diagonal types. -/
def relabel (j : Fin 4) : G.CrossedCore A :=
  if j = 0 then K else if j = 1 then K.rotateTwo else
    if j = 2 then K.reflect else K.rotateTwo.reflect

def arcIndexRelabel (j i : Fin 4) : Fin 4 :=
  if j = 0 then i else if j = 1 then i+2 else if j = 2 then 3-i else (3-i)+2

theorem arcInterior_relabel_iff (j i : Fin 4) (v : V) :
    (K.relabel j).ArcInterior i v ↔ K.ArcInterior (arcIndexRelabel j i) v := by
  fin_cases j
  · change K.ArcInterior i v ↔ K.ArcInterior i v
    rfl
  · change K.rotateTwo.ArcInterior i v ↔ K.ArcInterior (i+2) v
    exact K.arcInterior_rotateTwo_iff i v
  · change K.reflect.ArcInterior i v ↔ K.ArcInterior (3-i) v
    exact K.arcInterior_reflect_iff i v
  · change K.rotateTwo.reflect.ArcInterior i v ↔ K.ArcInterior ((3-i)+2) v
    exact (K.rotateTwo.arcInterior_reflect_iff i v).trans (K.arcInterior_rotateTwo_iff (3-i) v)

@[simp] theorem relabel_perimeterVertices (j : Fin 4) :
    (K.relabel j).perimeterVertices = K.perimeterVertices := by fin_cases j <;> rfl

@[simp] theorem relabel_interior (j : Fin 4) : (K.relabel j).interior = K.interior := by
  fin_cases j <;> rfl

end Flow8.SignedGraph.CrossedCore
