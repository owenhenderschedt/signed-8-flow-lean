import Flow8.DevosSeed.LinkageCircuitArcs
import Flow8.DevosSeed.ClaimFiveTrail

/-! Complementary arcs in a concrete incidence circuit, including parallel
edges. Parity forces a path in the unused edges and circuit minimality makes
that path exhaust the complement. -/

namespace Flow8.SignedGraph

open scoped BigOperators
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- If a concrete support has two odd vertices, they are in the same
component. -/
theorem reachable_of_odd_endpoints (A : Finset E) {u v : V}
    (huv : u ≠ v) (h : ∀ x, G.subgraphDegree A x % 2 =
      ((if u = x then 1 else 0) + (if v = x then 1 else 0)) % 2) :
    (G.underlyingOn (↑A : Set E)).Reachable u v := by
  classical
  by_contra hn
  let W := G.reachableShore A u
  have hu : u ∈ W := by simp [W]
  have hv : v ∉ W := fun h => hn (G.mem_reachableShore.mp h)
  have hsum := G.sum_subgraphDegree_eq_inside_boundary A W
  rw [show G.boundaryOn A W = ∅ from G.boundaryOn_reachable_eq_empty A u,
    Finset.card_empty, add_zero] at hsum
  have hrest : (∑ x ∈ W.erase u, G.subgraphDegree A x) =
      2 * ∑ x ∈ W.erase u, G.subgraphDegree A x / 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hxu : u ≠ x := Ne.symm (Finset.mem_erase.mp hx).1
    have hxv : v ≠ x := fun e => hv (e.symm ▸ (Finset.mem_erase.mp hx).2)
    have hp := h x
    simp [hxu, hxv] at hp
    omega
  have hp := h u
  simp [huv.symm] at hp
  rw [← Finset.sum_erase_add _ _ hu, hrest] at hsum
  omega

/-- A simple path contained in a circuit leaves exactly the edge set of the
opposite simple arc. -/
theorem CircuitOn.exists_complement_arc {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {u v : V} (huv : u ≠ v) (p : G.ActualWalk u v)
    (_hpV : p.vertices.Nodup) (hpE : p.edges.Nodup) (hp : p.edges.toFinset ⊆ C) :
    ∃ q : G.ActualWalk v u, q.vertices.Nodup ∧ q.edges.Nodup ∧
      q.edges.toFinset = C \ p.edges.toFinset := by
  classical
  let P := p.edges.toFinset
  let R := C \ P
  have hPR : Disjoint P R := Finset.disjoint_sdiff
  have hRC : R ⊆ C := Finset.sdiff_subset
  have hUnion : P ∪ R = C := Finset.union_sdiff_of_subset hp
  have hParity (x : V) : G.subgraphDegree R x % 2 =
      ((if v = x then 1 else 0) + (if u = x then 1 else 0)) % 2 := by
    have h₀ := G.subgraphDegree_union hPR x
    rw [hUnion] at h₀
    have h₁ := Nat.even_iff.mp (hC.even_degrees G x)
    have h₂ := G.subgraphDegree_actualTrail_mod_two p hpE x
    change G.subgraphDegree P x % 2 = _ at h₂
    omega
  have hr := G.reachable_of_odd_endpoints R huv.symm hParity
  obtain ⟨q,hqV,hqE,hq⟩ := G.exists_actual_path_of_reachable R hr
  let w := p.append q
  have hwSplit : w.edges = p.edges ++ q.edges := p.edges_append q
  have hwE : w.edges ≠ [] := by
    rw [hwSplit]
    exact List.append_ne_nil_of_left_ne_nil (p.edges_ne_nil_of_endpoints_ne huv) _
  have hTrail : w.edges.Nodup := by
    rw [hwSplit, List.nodup_append']
    refine ⟨hpE,hqE,?_⟩
    intro e he hf
    exact (Finset.disjoint_left.mp hPR) (List.mem_toFinset.mpr he) (hq e hf)
  have hwC : ∀ e ∈ w.edges, e ∈ C := by
    intro e he
    rw [hwSplit] at he
    exact (List.mem_append.mp he).elim (fun he => hp (List.mem_toFinset.mpr he))
      (fun he => hRC (hq _ he))
  have hDeg (x : V) : G.subgraphDegree C x ≤ 3 := by
    by_cases hx : x ∈ X
    · simp [hC.degree x hx]
    · simp [hC.degree_zero_of_not_mem G hx]
  have hw := G.circuitOn_of_nonempty_closed_trail_subcubic w hwE hTrail hwC hDeg
  have hEq := (hw.eq_of_subset_circuit G hC (fun e he => hwC e (List.mem_toFinset.mp he))).1
  refine ⟨q,hqV,hqE,?_⟩
  refine Finset.Subset.antisymm (fun e he => hq e (List.mem_toFinset.mp he)) ?_
  intro e he
  have he' : e ∈ w.edges := List.mem_toFinset.mp (hEq.symm ▸ hRC he)
  rw [hwSplit] at he'
  rcases List.mem_append.mp he' with he' | he'
  · exact ((Finset.disjoint_left.mp hPR) (List.mem_toFinset.mpr he') he).elim
  · exact List.mem_toFinset.mpr he'

end Flow8.SignedGraph
