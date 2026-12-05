import Flow8.DevosSeed.CrossedCore
import Flow8.DevosSeed.WateringClaimOneDegrees

/-! The first case in the last paragraph of the DeVos structural proof:
an off-perimeter component hits the first arc and also the second or
third arc. The positive tail is assembled from actual path segments. -/

namespace Flow8.Remaining.Data.Walk

variable {V E : Type*} {ends : E → Bool → V}

theorem exists_head_neighbor {u v : V} (p : Walk ends u v) (hN : p.vertices.Nodup)
    (hne : u ≠ v) :
    ∃ e ∈ p.edges, ∃ b : Bool,
      ends e b = u ∧ ends e (!b) ∈ p.vertices ∧ ends e (!b) ≠ u := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons e b p =>
    have hn := (List.nodup_cons.mp hN).1
    exact ⟨e, List.mem_cons_self, b, rfl,
      List.mem_cons_of_mem _ p.start_mem_vertices, fun h => hn (h ▸ p.start_mem_vertices)⟩

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E}

namespace CrossedCore

variable (K : G.CrossedCore A)

def ArcInterior (i : Fin 4) (v : V) : Prop :=
  v ∈ (K.arc i).vertices ∧ v ≠ K.corner i ∧ v ≠ K.corner (i+1)

theorem arcInterior_on_perimeter {i : Fin 4} {v : V} (h : K.ArcInterior i v) :
    v ∈ K.perimeterVertices := (K.perimeter_eq_vertices _).mpr ⟨i,h.1⟩

theorem arcInterior_ne_corner {i : Fin 4} {v : V} (h : K.ArcInterior i v) (j : Fin 4) :
    v ≠ K.corner j := by
  intro he
  rcases K.corner_on_arc i j (he ▸ h.1) with rfl|rfl
  · exact h.2.1 he
  · exact h.2.2 he

theorem arcInterior_not_other_arc {i j : Fin 4} {v : V} (hij : i ≠ j)
    (h : K.ArcInterior i v) : v ∉ (K.arc j).vertices := by
  intro hv
  obtain ⟨k,hk⟩ := K.different_arcs_meet_at_corner hij v h.1 hv
  exact K.arcInterior_ne_corner h k hk

/-- A1's first edge reaches an interior vertex, by Claim 11. -/
theorem exists_first_arc_interior
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0)) :
    ∃ (q : E) (b : Bool) (z : V), q ∈ A ∧ ¬ G.negative q ∧
      G.vertex q b = K.corner 0 ∧ G.vertex q (!b) = z ∧ K.ArcInterior 0 z := by
  have hne : K.corner 0 ≠ K.corner 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (K.corner_injective h)
  obtain ⟨e,he,b,h0,hN,hn⟩ := (K.arc 0).exists_head_neighbor (K.arc_nodup 0) hne
  obtain ⟨hEA,hEP⟩ := K.arc_positive 0 e he
  have hN' : G.vertex e (!b) ≠ K.corner 1 := fun h =>
    K.no_positive_first_side_edge bad e b hEA hEP h0 h
  exact ⟨e,b,_,hEA,hEP,h0,rfl,hN,hn,hN'⟩

private theorem perimeter_vertex_at_interior_of_outside_path {s t : V}
    (p : G.ActualWalk s t) (hpV : p.vertices.Nodup)
    (hpE : ∀ e ∈ p.edges, e ∈ A \ K.perimeterEdges)
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3) {v : V}
    (hv : v ∈ p.vertices) (hvP : v ∈ K.perimeterVertices) :
    v = s ∨ v = t := by
  classical
  by_contra hn
  have hs : s ≠ v := fun he => hn (Or.inl he.symm)
  have ht : t ≠ v := fun he => hn (Or.inr he.symm)
  let B := p.edges.toFinset
  have hB : B ⊆ A := fun e he => (Finset.mem_sdiff.mp (hpE e (List.mem_toFinset.mp he))).1
  have hd : Disjoint K.perimeterEdges B := Finset.disjoint_left.mpr fun e he hq =>
    (Finset.mem_sdiff.mp (hpE e (List.mem_toFinset.mp hq))).2 he
  have hDv := G.actual_path_degree p hpV (p.edges_nodup_of_vertices_nodup hpV) v
  have hD : G.subgraphDegree B v = 2 := by simpa [B,hs,ht,hv] using hDv
  have hSup := G.subgraphDegree_mono (Finset.union_subset K.perimeter_subset hB) v
  rw [G.subgraphDegree_union hd, K.perimeter_circuit.degree _ hvP, hD] at hSup
  have := hmax v
  omega

private theorem outside_path_avoids_diagonal_interior {s t : V}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (p : G.ActualWalk s t) (hpV : p.vertices.Nodup)
    (hpE : ∀ e ∈ p.edges, e ∈ A \ K.perimeterEdges)
    (hsP : s ∈ K.perimeterVertices) (htP : t ∈ K.perimeterVertices)
    (hs : ∀ i, s ≠ K.corner i) (ht : ∀ i, t ≠ K.corner i) :
    K.interior ∉ p.vertices := by
  classical
  intro hy
  have hsY : s ≠ K.interior := fun h => K.interior_outside (h ▸ hsP)
  have htY : t ≠ K.interior := fun h => K.interior_outside (h ▸ htP)
  have hP := G.actual_path_degree p hpV (p.edges_nodup_of_vertices_nodup hpV) K.interior
  have hPv : G.supportDegree p.edges.toFinset K.interior = 2 := by
    rw [G.supportDegree_eq_subgraphDegree]
    simpa [hsY, htY, hy] using hP
  obtain ⟨e,he,b,hb⟩ := G.exists_incident_of_supportDegree_pos (by rw [hPv]; decide)
  have heP := List.mem_toFinset.mp he
  have heA := (Finset.mem_sdiff.mp (hpE e heP)).1
  have hDiag := G.actual_path_degree K.diagonal K.diagonal_nodup
    (K.diagonal.edges_nodup_of_vertices_nodup K.diagonal_nodup) K.interior
  have hyD : K.interior ∈ K.diagonal.vertices := by simp [K.diagonal_vertices]
  have hDD : G.subgraphDegree K.diagonal.edges.toFinset K.interior = 2 := by
    simpa [(K.interior_ne_corner 3).symm, (K.interior_ne_corner 1).symm, hyD] using hDiag
  have hB : K.diagonal.edges.toFinset ⊆ A := fun f hf => K.diagonal_in f (List.mem_toFinset.mp hf)
  have heD := G.endpoint_mem_of_same_subgraphDegree hB heA b (by
    rw [hb, hDD,K.interior_degree_two])
  have hD := K.diagonal_vertex_cases (K.diagonal.end_mem_vertices_of_edge (List.mem_toFinset.mp heD) (!b))
  have hpMem := p.end_mem_vertices_of_edge heP (!b)
  rcases hD with h3 | hY | h1
  · have hh := K.perimeter_vertex_at_interior_of_outside_path p hpV hpE bad.shrubbery.subcubic
      (h3 ▸ hpMem) (K.hcorner 3)
    exact hh.elim (fun h => hs 3 h.symm) (fun h => ht 3 h.symm)
  · have hLoop : G.vertex e false = G.vertex e true := by
      cases b
      · exact hb.trans hY.symm
      · exact hY.trans hb.symm
    exact bad.loopless heA hLoop
  · have hh := K.perimeter_vertex_at_interior_of_outside_path p hpV hpE bad.shrubbery.subcubic
      (h1 ▸ hpMem) (K.hcorner 1)
    exact hh.elim (fun h => hs 1 h.symm) (fun h => ht 1 h.symm)

private theorem outside_path_positive {s t : V}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (p : G.ActualWalk s t) (hpV : p.vertices.Nodup)
    (hpE : ∀ e ∈ p.edges, e ∈ A \ K.perimeterEdges)
    (hs : ∀ i, s ≠ K.corner i) (ht : ∀ i, t ≠ K.corner i)
    (hy : K.interior ∉ p.vertices) :
    ∀ e ∈ p.edges, e ∈ A ∧ ¬ G.negative e := by
  intro e he
  have hA := (Finset.mem_sdiff.mp (hpE e he)).1
  refine ⟨hA,fun hn => ?_⟩
  have hNo (i : Fin 4) : K.corner i ∉ p.vertices := fun h =>
    (K.perimeter_vertex_at_interior_of_outside_path p hpV hpE bad.shrubbery.subcubic h
      (K.hcorner i)).elim (fun h => hs i h.symm) (fun h => ht i h.symm)
  rcases (K.negatives e hA).mp hn with rfl|rfl
  · exact hNo 0 (K.close_start ▸ p.end_mem_vertices_of_edge he K.close_bit)
  · have hm := K.diagonal_vertex_cases (K.diagonal.end_mem_vertices_of_edge K.second_on_diagonal false)
    have hP := p.end_mem_vertices_of_edge he false
    rcases hm with h3|hY|h1
    · exact hNo 3 (h3 ▸ hP)
    · exact hy (hY ▸ hP)
    · exact hNo 1 (h1 ▸ hP)

private theorem positive_arc_segment_of_split {i : Fin 4} {v : V}
    (l : G.ActualWalk (K.corner i) v) (r : G.ActualWalk v (K.corner (i+1)))
    (h : K.arc i = l.append r) :
    (∀ e ∈ l.edges, e ∈ A ∧ ¬ G.negative e) ∧
      (∀ e ∈ r.edges, e ∈ A ∧ ¬ G.negative e) := by
  constructor
  · intro e he
    apply K.arc_positive i e
    rw [h,Walk.edges_append,List.mem_append]
    exact Or.inl he
  · intro e he
    apply K.arc_positive i e
    rw [h,Walk.edges_append,List.mem_append]
    exact Or.inr he

/-- If a first-arc interior vertex is linked off the perimeter to an
interior vertex of A₂ or A₃, build the positive replacement of A₂. -/
theorem exists_positive_detour
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {s t : V} (hs : K.ArcInterior 0 s) (ht : K.ArcInterior 1 t ∨ K.ArcInterior 2 t)
    (hp : (G.underlyingOn (↑(A \ K.perimeterEdges) : Set E)).Reachable s t) :
    ∃ q : G.ActualWalk (K.corner 1) (K.corner 2),
      q.vertices.Nodup ∧ (∀ e ∈ q.edges, e ∈ A ∧ ¬ G.negative e) ∧
      (∀ v ∈ q.vertices, v ∉ (K.arc 3).vertices) ∧ K.interior ∉ q.vertices ∧ s ∈ q.vertices := by
  classical
  obtain ⟨p,hpV,_,hpE⟩ := G.exists_actual_path_of_reachable (A \ K.perimeterEdges) hp
  have pPos := K.outside_path_positive bad p hpV hpE (K.arcInterior_ne_corner hs)
    (fun i => ht.elim (fun h => K.arcInterior_ne_corner h i) (fun h => K.arcInterior_ne_corner h i))
    (K.outside_path_avoids_diagonal_interior bad p hpV hpE (K.arcInterior_on_perimeter hs)
      (ht.elim K.arcInterior_on_perimeter K.arcInterior_on_perimeter)
      (K.arcInterior_ne_corner hs)
      (fun i => ht.elim (fun h => K.arcInterior_ne_corner h i) (fun h => K.arcInterior_ne_corner h i)))
  have hP (v : V) (hv : v ∈ p.vertices) (hV : v ∈ K.perimeterVertices) : v = s ∨ v = t :=
    K.perimeter_vertex_at_interior_of_outside_path p hpV hpE bad.shrubbery.subcubic hv hV
  have hpY := K.outside_path_avoids_diagonal_interior bad p hpV hpE (K.arcInterior_on_perimeter hs)
    (ht.elim K.arcInterior_on_perimeter K.arcInterior_on_perimeter)
    (K.arcInterior_ne_corner hs)
    (fun i => ht.elim (fun h => K.arcInterior_ne_corner h i) (fun h => K.arcInterior_ne_corner h i))
  obtain ⟨l,r,he⟩ := (K.arc 0).exists_splitAt hs.1
  have hrN := l.append_right_vertices_nodup r (he ▸ K.arc_nodup 0)
  let q : G.ActualWalk (K.corner 1) s := r.reverse
  have hqN : q.vertices.Nodup := by simpa [q] using hrN
  have hqV (v : V) (hv : v ∈ q.vertices) : v ∈ (K.arc 0).vertices := by
    rw [he, Walk.mem_vertices_append]
    exact Or.inr (by simpa [q] using hv)
  have hqP : ∀ e ∈ q.edges, e ∈ A ∧ ¬ G.negative e := by
    intro e he'
    exact (K.positive_arc_segment_of_split l r he).2 e (by simpa [q] using he')
  have hq0 : K.corner 0 ∉ q.vertices := by
    intro hv
    have hr : K.corner 0 ∈ r.vertices := by simpa [q] using hv
    exact hs.2.1 (l.append_common_eq_of_nodup r (he ▸ K.arc_nodup 0)
      _ l.start_mem_vertices hr).symm
  have ht0 : t ∉ (K.arc 0).vertices :=
    ht.elim (K.arcInterior_not_other_arc (by decide : (1 : Fin 4) ≠ 0))
      (K.arcInterior_not_other_arc (by decide : (2 : Fin 4) ≠ 0))
  have hq3 (v : V) (hv : v ∈ q.vertices) : v ∉ (K.arc 3).vertices := by
    intro h3
    have h0 := hqV v hv
    obtain ⟨i,hi⟩ := K.different_arcs_meet_at_corner (by decide : (0 : Fin 4) ≠ 3) v h0 h3
    have hd0 := K.corner_on_arc 0 i (hi ▸ h0)
    have hd3 := K.corner_on_arc 3 i (hi ▸ h3)
    have hf := (by decide : ∀ i : Fin 4, (i = 0 ∨ i = 0+1) → (i = 3 ∨ i = 3+1) → i = 0) i hd0 hd3
    rw [hi,hf] at hv
    exact hq0 hv
  let qp := q.append p
  have hqp : qp.vertices.Nodup := q.append_vertices_nodup p hqN hpV (fun v hv hpv => by
    rcases hP v hpv ((K.perimeter_eq_vertices _).mpr ⟨0,hqV v hv⟩) with rfl|rfl
    · rfl
    · exact (ht0 (hqV _ hv)).elim)
  have hs3 := K.arcInterior_not_other_arc (by decide : (0 : Fin 4) ≠ 3) hs
  have ht3 := ht.elim (K.arcInterior_not_other_arc (by decide : (1 : Fin 4) ≠ 3))
    (K.arcInterior_not_other_arc (by decide : (2 : Fin 4) ≠ 3))
  have hP3 (v : V) (hv : v ∈ p.vertices) : v ∉ (K.arc 3).vertices := by
    intro h
    rcases hP v hv ((K.perimeter_eq_vertices _).mpr ⟨3,h⟩) with rfl|rfl
    · exact hs3 h
    · exact ht3 h
  have glue (u : G.ActualWalk t (K.corner 2)) (huN : u.vertices.Nodup)
      (huP : ∀ e ∈ u.edges, e ∈ A ∧ ¬ G.negative e)
      (huV : ∀ v ∈ u.vertices, v ∈ K.perimeterVertices)
      (hu0 : ∀ v ∈ u.vertices, v ∉ (K.arc 0).vertices)
      (hu3 : ∀ v ∈ u.vertices, v ∉ (K.arc 3).vertices) :
      ∃ Q : G.ActualWalk (K.corner 1) (K.corner 2),
        Q.vertices.Nodup ∧ (∀ e ∈ Q.edges, e ∈ A ∧ ¬ G.negative e) ∧
        (∀ v ∈ Q.vertices, v ∉ (K.arc 3).vertices) ∧ K.interior ∉ Q.vertices ∧ s ∈ Q.vertices := by
    let Q := qp.append u
    refine ⟨Q, qp.append_vertices_nodup u hqp huN ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hu
      rcases (Walk.mem_vertices_append q p v).mp hv with hq|hp
      · exact (hu0 v hu (hqV v hq)).elim
      · rcases hP v hp (huV v hu) with rfl|rfl
        · exact (hu0 _ hu hs.1).elim
        · rfl
    · intro e he
      simp only [Q,qp,Walk.edges_append,List.mem_append] at he
      exact he.elim (fun h => h.elim (hqP e) (pPos e)) (huP e)
    · intro v hv
      rcases (Walk.mem_vertices_append qp u v).mp hv with hpv|hu
      · exact ((Walk.mem_vertices_append q p v).mp hpv).elim (hq3 v) (hP3 v)
      · exact hu3 v hu
    · intro hv
      rcases (Walk.mem_vertices_append qp u K.interior).mp hv with hpv|hu
      · rcases (Walk.mem_vertices_append q p K.interior).mp hpv with hq|hp
        · exact K.interior_not_arc 0 (hqV _ hq)
        · exact hpY hp
      · exact K.interior_outside (huV _ hu)
    · exact (Walk.mem_vertices_append qp u s).mpr (Or.inl
        ((Walk.mem_vertices_append q p s).mpr (Or.inl q.end_mem_vertices)))
  rcases ht with ht|ht
  · obtain ⟨l',r',he'⟩ := (K.arc 1).exists_splitAt ht.1
    have huV (v : V) (hv : v ∈ r'.vertices) : v ∈ (K.arc 1).vertices :=
      he'.symm ▸ (Walk.mem_vertices_append l' r' v).mpr (Or.inr hv)
    refine glue r' (l'.append_right_vertices_nodup r' (he' ▸ K.arc_nodup 1))
      (K.positive_arc_segment_of_split l' r' he').2
      (fun v h => (K.perimeter_eq_vertices _).mpr ⟨1,huV v h⟩) ?_
      (fun v h h3 => K.arc1_disjoint_arc3 (huV v h) h3)
    intro v hv hv0
    obtain ⟨i,hi⟩ := K.different_arcs_meet_at_corner (by decide : (0 : Fin 4) ≠ 1) v hv0 (huV v hv)
    have h0 := K.corner_on_arc 0 i (hi ▸ hv0)
    have h1 := K.corner_on_arc 1 i (hi ▸ huV v hv)
    have hf := (by decide : ∀ i : Fin 4, (i=0 ∨ i=0+1) → (i=1 ∨ i=1+1) → i=1) i h0 h1
    rw [hi,hf] at hv
    exact ht.2.1 (l'.append_common_eq_of_nodup r' (he' ▸ K.arc_nodup 1)
      _ l'.start_mem_vertices hv).symm
  · obtain ⟨l',r',he'⟩ := (K.arc 2).exists_splitAt ht.1
    let u := l'.reverse
    have huV (v : V) (hv : v ∈ u.vertices) : v ∈ (K.arc 2).vertices :=
      he'.symm ▸ (Walk.mem_vertices_append l' r' v).mpr (Or.inl (by simpa [u] using hv))
    refine glue u (by simpa [u] using l'.append_left_vertices_nodup r' (he' ▸ K.arc_nodup 2))
      (fun e he => (K.positive_arc_segment_of_split l' r' he').1 e (by simpa [u] using he))
      (fun v h => (K.perimeter_eq_vertices _).mpr ⟨2,huV v h⟩) ?_ ?_
    · intro v hv hv0
      obtain ⟨i,hi⟩ := K.different_arcs_meet_at_corner (by decide : (0 : Fin 4) ≠ 2) v hv0 (huV v hv)
      have h0 := K.corner_on_arc 0 i (hi ▸ hv0)
      have h2 := K.corner_on_arc 2 i (hi ▸ huV v hv)
      exact (by decide : ∀ i : Fin 4, ¬ ((i=0 ∨ i=0+1) ∧ (i=2 ∨ i=2+1))) i ⟨h0,h2⟩
    · intro v hv hv3
      obtain ⟨i,hi⟩ := K.different_arcs_meet_at_corner (by decide : (2 : Fin 4) ≠ 3) v (huV v hv) hv3
      have h2 := K.corner_on_arc 2 i (hi ▸ huV v hv)
      have h3 := K.corner_on_arc 3 i (hi ▸ hv3)
      have hf := (by decide : ∀ i : Fin 4, (i=2 ∨ i=2+1) → (i=3 ∨ i=3+1) → i=3) i h2 h3
      rw [hi,hf] at hv
      exact ht.2.2 (l'.append_common_eq_of_nodup r' (he' ▸ K.arc_nodup 2) _
        (by simpa [u] using hv) r'.end_mem_vertices).symm

/-- The positive splice forbids an off-perimeter path from the first
neighbor on A₁ to the interior of A₂ or A₃. -/
theorem no_crossed_detour
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (e : E) (b : Bool) (s t : V) (he : e ∈ A) (hpos : ¬ G.negative e)
    (h0 : G.vertex e b = K.corner 0) (h1 : G.vertex e (!b) = s)
    (hs : K.ArcInterior 0 s) (ht : K.ArcInterior 1 t ∨ K.ArcInterior 2 t)
    (h : (G.underlyingOn (↑(A \ K.perimeterEdges) : Set E)).Reachable s t) : False := by
  obtain ⟨q,hqN,hqP,hq3,hqy,hqs⟩ := K.exists_positive_detour bad hs ht h
  exact K.contradict_of_positive_tail bad q hqN hqP hq3 hqy e b s he hpos h0 h1 hqs

end CrossedCore
end Flow8.SignedGraph
