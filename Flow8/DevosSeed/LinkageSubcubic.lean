import Flow8.DevosSeed.LinkageCycle
import Flow8.Partition
import Mathlib.Data.Finset.Card

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

private theorem boundary_erase_has_end {c : V} {e : E}
    (he : e ∈ G.boundary (Finset.univ.erase c)) :
    G.vertex e false = c ∨ G.vertex e true = c := by
  classical
  by_contra h
  have h₀ : G.vertex e false ≠ c := fun h₀ => h (Or.inl h₀)
  have h₁ : G.vertex e true ≠ c := fun h₁ => h (Or.inr h₁)
  simp [boundary, h₀, h₁] at he

omit [Fintype V] in
private theorem incident_filter_card_bound
    {c : V} {A : Finset E} (hA : ∀ e ∈ A, G.vertex e false = c ∨ G.vertex e true = c) :
    A.card ≤ G.degree c := by
  classical
  let I := Finset.univ.filter (fun a : Incidence E => G.atVertex a = c)
  let map (e : A) : I :=
    ⟨(e.val, if G.vertex e.val false = c then false else true), by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h : G.vertex e.val false = c
      · simp [atVertex, h]
      · have h' := (hA e.val e.property).resolve_left h
        simpa [atVertex, h] using h'⟩
  have hinj : Function.Injective map := by
    intro e f he
    exact Subtype.ext (congrArg (fun a : I => a.val.1) he)
  have hh := Fintype.card_le_of_injective map hinj
  rwa [Fintype.card_coe, Fintype.card_coe] at hh

/-- Deleting one vertex preserves reachability in a genuinely bridgeless
subcubic multigraph. This argument counts concrete incidences, not simple
neighbors, so parallel edges are permitted. -/
theorem underlying_avoidsOne_of_subcubic_twoEdgeCuts
    (hSub : ∀ v, G.degree v ≤ 3)
    (hCut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundary S).card) :
    AvoidsOne G.underlying := by
  classical
  intro c u v huc hvc
  let S : Finset V := Finset.univ.erase c
  have hu : u ∈ S := by simp [S, huc]
  have hv : v ∈ S := by simp [S, hvc]
  let uu : {w : V // w ∈ S} := ⟨u,hu⟩
  let vv : {w : V // w ∈ S} := ⟨v,hv⟩
  let U := (G.induced S).connectedComponentMk uu
  let W := (G.induced S).connectedComponentMk vv
  by_cases hUW : U = W
  · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hUW
    let g : G.induced S →g G.underlying := ⟨Subtype.val, fun h => h⟩
    refine ⟨p.map g, ?_⟩
    intro h
    rw [Walk.support_map] at h
    obtain ⟨a, _, ha⟩ := List.mem_map.mp h
    change a.val = c at ha
    have hne : a.val ≠ c := by simpa [S] using a.property
    exact hne ha
  · exfalso
    let SU := G.componentPart S U
    let SW := G.componentPart S W
    let A := G.boundary SU
    let B := G.boundary SW
    have hU : SU ⊆ S := G.componentPart_subset S U
    have hW : SW ⊆ S := G.componentPart_subset S W
    have hc : c ∉ S := by simp [S]
    have hcU : c ∉ SU := fun h => hc (hU h)
    have hcW : c ∉ SW := fun h => hc (hW h)
    have hproperU : SU ≠ Finset.univ := fun h => hcU (h.symm ▸ Finset.mem_univ _)
    have hproperW : SW ≠ Finset.univ := fun h => hcW (h.symm ▸ Finset.mem_univ _)
    have hcardU : 2 ≤ A.card := hCut SU (G.componentPart_nonempty S U) hproperU
    have hcardW : 2 ≤ B.card := hCut SW (G.componentPart_nonempty S W) hproperW
    have hDis := G.componentPart_disjoint hUW
    have hAU (e : E) (he : e ∈ A) : G.vertex e false = c ∨ G.vertex e true = c :=
      G.boundary_erase_has_end ((G.boundary_componentPart_subset S U) he)
    have hBW (e : E) (he : e ∈ B) : G.vertex e false = c ∨ G.vertex e true = c :=
      G.boundary_erase_has_end ((G.boundary_componentPart_subset S W) he)
    have hAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro e ha hb
      have hEnd := hAU e ha
      change e ∈ G.boundary SU at ha
      change e ∈ G.boundary SW at hb
      simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases hEnd with h | h
      · rw [h] at ha hb
        have hu' : G.vertex e true ∈ SU := by
          by_contra hnot
          exact ha (propext ⟨fun h => (hcU h).elim, fun h => (hnot h).elim⟩)
        have hw' : G.vertex e true ∈ SW := by
          by_contra hnot
          exact hb (propext ⟨fun h => (hcW h).elim, fun h => (hnot h).elim⟩)
        exact Finset.disjoint_left.mp hDis hu' hw'
      · rw [h] at ha hb
        have hu' : G.vertex e false ∈ SU := by
          by_contra hnot
          exact ha (propext ⟨fun h => (hnot h).elim, fun h => (hcU h).elim⟩)
        have hw' : G.vertex e false ∈ SW := by
          by_contra hnot
          exact hb (propext ⟨fun h => (hnot h).elim, fun h => (hcW h).elim⟩)
        exact Finset.disjoint_left.mp hDis hu' hw'
    have hsmall : (A ∪ B).card ≤ G.degree c := G.incident_filter_card_bound
      (fun e he => (Finset.mem_union.mp he).elim (hAU e) (hBW e))
    rw [Finset.card_union_of_disjoint hAB] at hsmall
    have hS := hSub c
    omega

theorem underlying_twoConnected_of_subcubic_twoEdgeCuts
    (hConn : G.underlying.Connected)
    (hOther : ∀ u v : V, u ≠ v → ∃ z, z ≠ u ∧ z ≠ v)
    (hSub : ∀ v, G.degree v ≤ 3)
    (hCut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundary S).card) :
    TwoConnected G.underlying :=
  ⟨hConn.preconnected, G.underlying_avoidsOne_of_subcubic_twoEdgeCuts hSub hCut, hOther⟩

end Flow8.SignedGraph
