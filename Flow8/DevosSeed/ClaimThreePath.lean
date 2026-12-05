import Flow8.DevosSeed.ClaimThree

/-! The path assertion in Claim 3, retaining concrete multigraph edges. -/
namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem vertices_inside_of_edges_inside {A : Finset E} {S : Finset V} {u v : V}
    (w : G.ActualWalk u v) (hu : u ∈ S)
    (hw : ∀ e ∈ w.edges, e ∈ G.edgesInside A S) :
    ∀ x ∈ w.vertices, x ∈ S := by
  induction w with
  | nil u =>
    intro x hx
    have h : x = u := by simpa [Remaining.Data.Walk.vertices] using hx
    simpa [h] using hu
  | @cons e b v' t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact hu
    · have h := (G.mem_edgesInside.mp (hw e List.mem_cons_self)).2
      have hStart : G.vertex e (!b) ∈ S := by cases b <;> simp_all
      exact ih hStart (fun f hf => hw f (List.mem_cons_of_mem _ hf)) x ht

theorem exists_port_end {A : Finset E} {S : Finset V} {e : E}
    (he : e ∈ G.boundaryOn A S) :
    ∃ b : Bool, G.vertex e b ∈ S ∧ G.vertex e (!b) ∉ S := by
  classical
  have hc := (G.mem_boundaryOn.mp he).2
  by_cases h : G.vertex e false ∈ S
  · exact ⟨false,h,fun hh => hc (propext ⟨fun _ => hh,fun _ => h⟩)⟩
  · exact ⟨true,by by_contra hn; exact hc (propext ⟨fun x => (h x).elim,fun x => (hn x).elim⟩),h⟩

/-- A connected two-cut shore of ambient degree-two vertices is exactly a
path joining the two inner ends of the cut. The path may be trivial when
the shore is a singleton. -/
theorem path_of_connected_twoCut_degree_two {A : Finset E} {S : Finset V}
    (hConn : G.ConnectedOn (G.edgesInside A S) S)
    (hCut : (G.boundaryOn A S).card = 2)
    (hDeg : ∀ v ∈ S, G.subgraphDegree A v = 2) :
    ∃ (e f : E) (b c : Bool), e ≠ f ∧ G.boundaryOn A S = {e,f} ∧
      ∃ p : G.ActualWalk (G.vertex e b) (G.vertex f c),
        p.vertices.Nodup ∧ p.edges.Nodup ∧ p.vertices.toFinset = S ∧
        p.edges.toFinset = G.edgesInside A S := by
  classical
  obtain ⟨e,f,hef,hCut'⟩ := Finset.card_eq_two.mp hCut
  have heCut : e ∈ G.boundaryOn A S := by simp [hCut']
  have hfCut : f ∈ G.boundaryOn A S := by simp [hCut']
  obtain ⟨b,hb,hb'⟩ := G.exists_port_end heCut
  obtain ⟨c,hc,hc'⟩ := G.exists_port_end hfCut
  let B := G.edgesInside A S
  obtain ⟨p,hpV,hpE,hpB⟩ := G.exists_actual_path_of_reachable B
    (G.reachable_of_connectedOn hConn hb hc)
  refine ⟨e,f,b,c,hef,hCut',p,hpV,hpE,?_⟩
  let P := p.edges.toFinset
  let Y := p.vertices.toFinset
  have hPB : P ⊆ B := fun k hk => hpB k (List.mem_toFinset.mp hk)
  have hYS : Y ⊆ S := fun v hv =>
    G.vertices_inside_of_edges_inside p hb hpB v (List.mem_toFinset.mp hv)
  have hBn (d : E) (hd : d ∈ G.boundaryOn A S) : d ∉ B := by
    intro h
    have hh := (G.mem_edgesInside.mp h).2
    exact (G.mem_boundaryOn.mp hd).2 (propext ⟨fun _ => hh.2,fun _ => hh.1⟩)
  have hEn : Disjoint P ({e,f} : Finset E) := by
    apply Finset.disjoint_left.mpr
    intro d hP hE
    have hd : d ∈ G.boundaryOn A S := hCut'.symm ▸ hE
    exact hBn d hd (hPB hP)
  let K := P ∪ ({e,f} : Finset E)
  have hKA : K ⊆ A := by
    apply Finset.union_subset (fun d hd => (G.mem_edgesInside.mp (hPB hd)).1)
    intro d hd
    have hh : d ∈ G.boundaryOn A S := hCut'.symm ▸ hd
    exact (G.mem_boundaryOn.mp hh).1
  have hSat (x : V) (hx : x ∈ Y) : G.subgraphDegree K x = 2 := by
    have hSx := hYS hx
    have hOtherE : G.vertex e (!b) ≠ x := fun h => hb' (h.symm ▸ hSx)
    have hOtherF : G.vertex f (!c) ≠ x := fun h => hc' (h.symm ▸ hSx)
    have hP := G.actual_path_degree p hpV hpE x
    rw [if_pos (List.mem_toFinset.mp hx)] at hP
    change G.subgraphDegree P x + (if G.vertex e b = x then 1 else 0) +
      (if G.vertex f c = x then 1 else 0) = 2 at hP
    change G.subgraphDegree (P ∪ ({e,f} : Finset E)) x = 2
    rw [G.subgraphDegree_union hEn]
    have hd : Disjoint ({e} : Finset E) {f} := by simp [hef]
    rw [show ({e,f} : Finset E) = {e} ∪ {f} by simp,
      G.subgraphDegree_union hd, G.single_subgraphDegree, G.single_subgraphDegree]
    cases b <;> cases c <;> simp only [Bool.not_true, Bool.not_false] at hOtherE hOtherF <;>
      simp only [hOtherE,hOtherF,if_false, Nat.zero_add, Nat.add_zero] <;> omega
  have hExtra (d : E) (hd : d ∈ B) (i : Bool) (hi : G.vertex d i ∈ Y) : d ∈ P := by
    by_contra hn
    have hk : d ∉ K := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hn h
      · exact hBn d (hCut'.symm ▸ h) hd
    have hdis : Disjoint K ({d} : Finset E) := (Finset.disjoint_singleton_left.mpr hk).symm
    have hsub : K ∪ {d} ⊆ A := Finset.union_subset hKA
      (Finset.singleton_subset_iff.mpr (G.mem_edgesInside.mp hd).1)
    have h := G.subgraphDegree_mono hsub (G.vertex d i)
    rw [G.subgraphDegree_union hdis, hSat _ hi, hDeg _ (hYS hi)] at h
    have hm : d ∈ ({d} : Finset E) := by simp
    have hpos := G.subgraphDegree_pos_of_endpoint hm i
    omega
  have hNo (d : E) (hd : d ∈ B) : d ∉ G.boundaryOn B Y := by
    intro h
    apply (G.mem_boundaryOn.mp h).2
    apply propext
    constructor <;> intro hx
    · exact List.mem_toFinset.mpr (p.end_mem_vertices_of_edge
        (List.mem_toFinset.mp (hExtra d hd false hx)) true)
    · exact List.mem_toFinset.mpr (p.end_mem_vertices_of_edge
        (List.mem_toFinset.mp (hExtra d hd true hx)) false)
  have hy : Y = S := by
    apply Finset.Subset.antisymm hYS
    intro x hx
    have hR := G.reachable_of_connectedOn hConn hb hx
    have h := G.reach_preserves_mem_of_no_boundary Y (↑B : Set E) Set.Subset.rfl hNo hR
    exact h.mp (List.mem_toFinset.mpr p.start_mem_vertices)
  refine ⟨hy,Finset.Subset.antisymm hPB ?_⟩
  intro d hd
  exact hExtra d hd false (hy.symm ▸ (G.mem_edgesInside.mp hd).2.1)

namespace MinimalBadWatering

variable {G}

/-- Claim 3 in its full form. -/
theorem balanced_twoCut_path
    {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    {S : Finset V} (hS : S ⊂ G.wateringVertices A)
    (hSize : 2 ≤ S.card)
    (hCut : (G.boundaryOn A S).card = 2)
    (hBal : G.BalancedOn (G.edgesInside A S))
    (hOut : G.UnbalancedThetaOn (G.outsideSupport A S) ∨
      (G.BalancedOn (G.outsideSupport A S) ∧
        ∃ T Y, T ⊆ G.outsideSupport A S ∧ G.CircuitOn T Y)) :
    (∀ v ∈ S, G.subgraphDegree A v = 2) ∧
    ∃ (e f : E) (b c : Bool), e ≠ f ∧ G.boundaryOn A S = {e,f} ∧
      ∃ p : G.ActualWalk (G.vertex e b) (G.vertex f c),
        p.vertices.Nodup ∧ p.edges.Nodup ∧ p.vertices.toFinset = S ∧
        p.edges.toFinset = G.edgesInside A S := by
  have hD (v : V) (hv : v ∈ S) := bad.balanced_twoCut_degree_two hS hCut hBal hOut hv
  have hC := G.connectedOn_inside_of_small_boundary bad.connected_active bad.bridgelessOn
    (Finset.card_pos.mp (by omega)) hS (by omega)
  exact ⟨hD,G.path_of_connected_twoCut_degree_two hC hCut hD⟩

end MinimalBadWatering
end Flow8.SignedGraph
