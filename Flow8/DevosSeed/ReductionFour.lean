import Flow8.DevosSeed.ReductionDegree
import Flow8.DevosSeed.Shrubbery

/-! In an edge-minimal cubic counterexample to the modular-six seed
theorem, a balanced four-circuit can be switched positive, contracted,
split back to a smaller cubic graph, and expanded again. -/

namespace Flow8.SignedGraph

open scoped BigOperators

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)

omit [Fintype V] [Fintype E] in
theorem circuit_card_eq_vertex_card {C : Finset E} {X : Finset V} (h : G.CircuitOn C X) :
    C.card = X.card := by
  have hin : G.edgesInside C X = C := Finset.Subset.antisymm (Finset.filter_subset _ _) h.inside
  have hbd : G.boundaryOn C X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heC,heX⟩ := G.mem_boundaryOn.mp he
    obtain ⟨_,h₀,h₁⟩ := G.mem_edgesInside.mp (h.inside heC)
    exact heX (propext ⟨fun _ => h₁, fun _ => h₀⟩)
  have hs := G.sum_subgraphDegree_eq_inside_boundary C X
  have ht : (∑ v ∈ X, G.subgraphDegree C v) = 2 * X.card := by
    calc
      _ = ∑ _v ∈ X, 2 := Finset.sum_congr rfl (fun v hv => h.degree v hv)
      _ = _ := by simp [Nat.mul_comm]
  rw [ht, hin, hbd, Finset.card_empty, add_zero] at hs
  omega

omit [Fintype V] in
theorem evenSupport_of_circuitOn {C : Finset E} {X : Finset V} (h : G.CircuitOn C X) :
    G.EvenSupport C := by
  classical
  intro v
  have heq :
      (Finset.univ.filter (fun a : Incidence E => a.1 ∈ C ∧ G.vertex a.1 a.2 = v)).card =
      G.subgraphDegree C v := by
    unfold subgraphDegree
    congr 1
    ext ⟨e,b⟩
    simp [atVertex]
  change Even ((Finset.univ.filter (fun a : Incidence E =>
    a.1 ∈ C ∧ G.vertex a.1 a.2 = v)).card)
  rw [heq]
  by_cases hv : v ∈ X
  · rw [h.degree v hv]
    exact ⟨1,rfl⟩
  · have hz : (Finset.univ.filter (fun a : Incidence E =>
          a.1 ∈ C ∧ G.vertex a.1 a.2 = v)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haC,haV⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨_,h₀,h₁⟩ := G.mem_edgesInside.mp (h.inside haC)
      apply hv
      rw [← haV]
      cases a.2
      · exact h₀
      · exact h₁
    rw [← heq, hz, Finset.card_empty]
    exact ⟨0,rfl⟩

omit [Fintype V] [Fintype E] in
theorem collapseShore_reachable_of_circuit {C : Finset E} {X : Finset V}
    (h : G.CircuitOn C X) (u v : V) (he : collapseShore X u = collapseShore X v) :
    (G.underlyingOn ↑C).Reachable u v := by
  by_cases hu : u ∈ X
  · have hv : v ∈ X := (collapseShore_eq_none X v).mp
      (he.symm.trans ((collapseShore_eq_none X u).mpr hu))
    let g : ((G.underlyingOn ↑C).induce (↑X : Set V)) →g G.underlyingOn ↑C :=
      ⟨Subtype.val, fun {_ _} hh => hh⟩
    have hc : ((G.underlyingOn ↑C).induce (↑X : Set V)).Connected := h.connected
    exact (hc ⟨u,hu⟩ ⟨v,hv⟩).map g
  · let a : {u : V // u ∉ X} := ⟨u,hu⟩
    have ha : collapseShore X u = some a := (collapseShore_eq_some X u a).mpr rfl
    have hv : v = u := (collapseShore_eq_some X v a).mp (he.symm.trans ha)
    rw [hv]

theorem hasBalancedModSix_of_balanced_four
    (ih : DeVosSmallerCubic.{u} (Fintype.card E))
    (hcubic : G.Cubic) (hconn : G.underlying.Connected) (hA : G.FlowAdmissible)
    {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (h4 : C.card = 4) (hbal : G.BalancedOn C) :
    G.HasBalancedModSix := by
  classical
  obtain ⟨s,hs,hcomp⟩ := hbal
  let J := G.switchBy s
  have hPos (e : E) (he : e ∈ C) : ¬ J.negative e :=
    (G.compatible_iff_switchBy_positive s hs e).mp (hcomp e he)
  have hJC : J.underlying.Connected := hconn
  have hJA : J.FlowAdmissible := (G.flowAdmissible_switchBy_iff s hs).mpr hA
  have hJCir : J.CircuitOn C X := ⟨hC.nonempty,hC.inside,hC.connected,hC.degree⟩
  have hX4 : X.card = 4 := (G.circuit_card_eq_vertex_card hC).symm.trans h4
  let q := collapseShore X
  have hq : Function.Surjective q := collapseShore_surjective hC.nonempty
  have hCol : J.CollapsedEdges q C := by
    intro e he
    obtain ⟨_,h₀,h₁⟩ := G.mem_edgesInside.mp (hC.inside he)
    exact ((collapseShore_eq_none X _).mpr h₀).trans
      ((collapseShore_eq_none X _).mpr h₁).symm
  let K := J.contractPositive q C
  have hKC : K.underlying.Connected := J.connected_contract q C hCol hq hJC
  have hKA : K.FlowAdmissible := J.flowAdmissible_contractPositive q C hCol hPos hJA
  have hK4 : K.degree none = 4 := by
    have h := J.degree_contractPositive q C hCol none
    have hF : Finset.univ.filter (fun v => q v = none) = X := by
      ext v
      simp [q, collapseShore_eq_none]
    have hD : C.filter (fun e => q (J.vertex e false) = none) = C := by
      apply Finset.filter_eq_self.mpr
      intro e he
      exact (collapseShore_eq_none X _).mpr (G.mem_edgesInside.mp (hC.inside he)).2.1
    rw [hF,hD,h4] at h
    have hdeg (v : V) : J.degree v = 3 := hcubic v
    simp_rw [hdeg] at h
    simp [hX4] at h
    exact (by change (J.contractPositive q C).degree none = 4; omega)
  have hK3 (w : Option {v : V // v ∉ X}) (hw : w ≠ none) : K.degree w = 3 := by
    cases w with
    | none => exact (hw rfl).elim
    | some v =>
      have h := J.degree_contractPositive q C hCol (some v)
      have hF : Finset.univ.filter (fun w => q w = some v) = {v.val} := by
        ext w
        simp [q, collapseShore_eq_some]
      have hD : C.filter (fun e => q (J.vertex e false) = some v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he,hqE⟩ := Finset.mem_filter.mp he
        have hqN : q (J.vertex e false) = none :=
          (collapseShore_eq_none X _).mpr (G.mem_edgesInside.mp (hC.inside he)).2.1
        rw [hqN] at hqE
        cases hqE
      rw [hF,hD,Finset.sum_singleton,Finset.card_empty,mul_zero,add_zero] at h
      exact h.trans (hcubic v.val)
  have hkcard : Fintype.card (RetainedEdges C) + 1 < Fintype.card E := by
    rw [card_retainedEdges, h4]
    have hCsize : C.card ≤ Fintype.card E := Finset.card_le_univ C
    omega
  have hk := K.hasBalancedModSix_of_degreeFour ih hkcard none hK4 hK3 hKC hKA
  apply (G.hasBalancedModSix_switchBy_iff s hs).mp
  exact J.lift_balancedModSix_positiveShortCycle q C hCol hPos hq
    (J.collapseShore_reachable_of_circuit hJCir) (by omega)
    (J.evenSupport_of_circuitOn hJCir) hk

end Flow8.SignedGraph
