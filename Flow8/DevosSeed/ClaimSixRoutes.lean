import Flow8.DevosSeed.ClaimSixFibres
import Flow8.DevosSeed.ClaimFiveArcs
import Flow8.DevosSeed.LinkageBarrierPaths

/-! Claim 6 route selection. On an unbalanced component one can freely
choose the route sign. Other nontrivial fibres supply either a degree-two
vertex or an omitted opposite-sign parallel edge. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {B F : Finset E} {k : G.supportComponent B}

noncomputable def QuotientRoute.repath (R : G.QuotientRoute B F k)
    (p : G.ActualWalk (G.atVertex R.p₀) (G.atVertex R.p₁)) (hv : p.vertices.Nodup)
    (he : p.edges.Nodup) (hB : ∀ e ∈ p.edges, e ∈ B) : G.QuotientRoute B F k where
  p₀ := R.p₀
  p₁ := R.p₁
  distinct := R.distinct
  ports := R.ports
  walk := p
  vertices_nodup := hv
  edges_nodup := he
  kept := hB
  confined := fun x hx => G.mem_supportFibre.mp (G.actualWalk_verts_in_supportFibre B k p
    (G.mem_supportFibre.mpr (G.mem_quotientPorts.mp (R.port₀)).2) hB x hx)

lemma QuotientRoute.distinct_port_vertices {A : Finset E} (R : G.QuotientRoute B F k)
    (hD : Disjoint B F) (hBA : B ⊆ A) (hFA : F ⊆ A) (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hSize : 2 ≤ (G.supportFibre B k).card) (hBr : G.BridgelessOn B) :
    G.atVertex R.p₀ ≠ G.atVertex R.p₁ := by
  classical
  let u := G.atVertex R.p₀
  have hU : u ∈ G.supportFibre B k := G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₀).2
  intro hPort
  have hF : G.subgraphDegree F u = 2 := by
    rw [R.degree_ports (G.mem_supportFibre.mp hU)]
    simp [u,← hPort]
  obtain ⟨e,he,b,hbv⟩ := G.exists_incident_of_connectedOn (G.supportFibre_connected B k) hSize hU
  have hBu := G.two_le_degree_of_incident_of_bridgelessOn hBr (G.mem_edgesInside.mp he).1 b
  rw [hbv] at hBu
  have hAu := G.subgraphDegree_mono (Finset.union_subset hBA hFA) u
  rw [G.subgraphDegree_union hD, hF] at hAu
  have hm := hMax u
  omega

lemma QuotientRoute.arcs_of_unbalanced (R : G.QuotientRoute B F k)
    (hCirc : G.CircuitOn (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k))
    (hUn : ¬ G.BalancedOn (G.edgesInside B (G.supportFibre B k)))
    (hPorts : G.atVertex R.p₀ ≠ G.atVertex R.p₁) :
    Nonempty (G.CircuitArcPair (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k)
      (G.atVertex R.p₀) (G.atVertex R.p₁)) :=
  hCirc.exists_arc_pair G hUn (G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₀).2)
    (G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₁).2) hPorts

lemma QuotientRoute.of_arc_head (R : G.QuotientRoute B F k)
    (a : G.CircuitArcPair (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k)
      (G.atVertex R.p₀) (G.atVertex R.p₁)) : ∃ S : G.QuotientRoute B F k, S.walk.edges.toFinset = a.head.edges.toFinset ∧
        S.walk.vertices = a.head.vertices := by
  let S := R.repath G a.head a.head_vertices a.head_edges (fun e he =>
    (G.mem_edgesInside.mp (a.partition ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he))).1)
  exact ⟨S,rfl,rfl⟩

lemma QuotientRoute.of_arc_tail (R : G.QuotientRoute B F k)
    (a : G.CircuitArcPair (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k)
      (G.atVertex R.p₀) (G.atVertex R.p₁)) : ∃ S : G.QuotientRoute B F k, S.walk.edges.toFinset = a.tail.edges.toFinset ∧
        S.walk.vertices.toFinset = a.tail.vertices.toFinset := by
  have hB (e : E) (he : e ∈ a.tail.reversePath.edges) : e ∈ B := by
    have hm : e ∈ a.tail.edges.toFinset := by simpa using he
    exact (G.mem_edgesInside.mp (a.partition ▸ Finset.mem_union_right _ hm)).1
  let S := R.repath G a.tail.reversePath (by simpa using a.tail_vertices) (by simpa using a.tail_edges) hB
  exact ⟨S,by simp [S,QuotientRoute.repath],by simp [S,QuotientRoute.repath]⟩

/-- On a nontrivial unbalanced-circuit fibre, routes of both parities are
available because the two complementary arcs have opposite parity. -/
theorem QuotientRoute.exists_other_parity (R : G.QuotientRoute B F k)
    (hCirc : G.CircuitOn (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k))
    (hUn : ¬ G.BalancedOn (G.edgesInside B (G.supportFibre B k)))
    (hPorts : G.atVertex R.p₀ ≠ G.atVertex R.p₁) (q : ZMod 2) :
    ∃ S : G.QuotientRoute B F k, G.negativeParityOn S.walk.edges.toFinset = q := by
  obtain ⟨a⟩ := R.arcs_of_unbalanced G hCirc hUn hPorts
  have h := G.negativeParityOn_union a.disjoint
  rw [a.partition,hCirc.negativeParity_one_of_unbalanced G hUn] at h
  obtain ⟨S,hSE,_⟩ := R.of_arc_head G a
  obtain ⟨T,hTE,_⟩ := R.of_arc_tail G a
  rw [← hSE,← hTE] at h
  by_cases hs : G.negativeParityOn S.walk.edges.toFinset = q
  · exact ⟨S,hs⟩
  · refine ⟨T,?_⟩
    rcases (show q = 0 ∨ q = 1 by by_cases hq : q = 0; exact Or.inl hq; exact Or.inr (two_eq_one_of_ne_zero _ hq)) with rfl | rfl
    · rw [two_eq_one_of_ne_zero _ hs] at h
      exact add_left_cancel (h.symm.trans (add_zero (1 : ZMod 2)).symm)
    · have hs' : G.negativeParityOn S.walk.edges.toFinset = 0 := by
        by_contra hz
        exact hs (two_eq_one_of_ne_zero _ hz)
      simpa [hs'] using h.symm

/-- Any specified vertex of a large enough two-connected fibre can be
included in a route. -/
theorem QuotientRoute.exists_through_of_twoConnected (R : G.QuotientRoute B F k)
    (hTwo : Flow8.DevosSeed.Linkage.TwoConnected
      ((G.underlyingOn (↑(G.edgesInside B (G.supportFibre B k)) : Set E)).induce (↑(G.supportFibre B k) : Set V)))
    (hPorts : G.atVertex R.p₀ ≠ G.atVertex R.p₁) {x : V} (hx : x ∈ G.supportFibre B k) :
    ∃ S : G.QuotientRoute B F k, x ∈ S.walk.vertices := by
  classical
  let U := G.supportFibre B k
  let I := G.edgesInside B U
  let H := G.underlyingOn (↑I : Set E)
  let J := H.induce (↑U : Set V)
  let a : (↑U : Set V) := ⟨G.atVertex R.p₀,G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₀).2⟩
  let b : (↑U : Set V) := ⟨G.atVertex R.p₁,G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₁).2⟩
  let z : (↑U : Set V) := ⟨x,hx⟩
  have hne : a ≠ b := fun h => hPorts (congrArg Subtype.val h)
  by_cases ha : z = a
  · exact ⟨R,(show G.atVertex R.p₀ = x from (congrArg Subtype.val ha).symm) ▸ R.walk.start_mem_vertices⟩
  by_cases hb : z = b
  · exact ⟨R,(show G.atVertex R.p₁ = x from (congrArg Subtype.val hb).symm) ▸ R.walk.end_mem_vertices⟩
  let T : Finset (↑U : Set V) := {a,b}
  have hz : z ∉ T := by simp [T,ha,hb]
  obtain ⟨fan⟩ := Flow8.DevosSeed.Linkage.exists_two_fan J hTwo hz
    (show a ∈ T by simp [T]) (show b ∈ T by simp [T]) hne
  obtain ⟨p,hp,hzp,_⟩ := Flow8.DevosSeed.Linkage.two_fan_path_through_root J fan hz (show T = {a,b} by rfl)
  let inc : J →g H := ⟨Subtype.val,id⟩
  let q := p.map inc
  have hq : q.IsPath := hp.map (f := inc) Subtype.val_injective
  obtain ⟨r,hV,hE,hI⟩ := G.exists_lift_supported_walk I q
  have hrV : r.vertices.Nodup := hV ▸ hq.support_nodup
  have hrE : r.edges.Nodup := by
    apply List.Nodup.of_map G.unorderedEnds
    rw [hE]
    exact hq.isTrail.edges_nodup
  let S := R.repath G r hrV hrE (fun e he => (G.mem_edgesInside.mp (hI e he)).1)
  refine ⟨S,?_⟩
  change x ∈ r.vertices
  rw [hV,Walk.support_map]
  exact List.mem_map_of_mem hzp

/-- On a circuit one of the two arcs visits any specified vertex. -/
theorem QuotientRoute.exists_through_of_unbalanced (R : G.QuotientRoute B F k)
    (hCirc : G.CircuitOn (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k))
    (hUn : ¬ G.BalancedOn (G.edgesInside B (G.supportFibre B k)))
    (hPorts : G.atVertex R.p₀ ≠ G.atVertex R.p₁) {x : V} (hx : x ∈ G.supportFibre B k) :
    ∃ S : G.QuotientRoute B F k, x ∈ S.walk.vertices := by
  obtain ⟨a⟩ := R.arcs_of_unbalanced G hCirc hUn hPorts
  rw [← a.covers,Finset.mem_union] at hx
  rcases hx with hx | hx
  · obtain ⟨S,_,h⟩ := R.of_arc_head G a
    exact ⟨S,h.symm ▸ List.mem_toFinset.mp hx⟩
  · obtain ⟨S,_,h⟩ := R.of_arc_tail G a
    exact ⟨S,List.mem_toFinset.mp (h.symm ▸ hx)⟩

end Flow8.SignedGraph
