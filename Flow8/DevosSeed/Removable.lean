import Flow8.DevosSeed.WateringBalanced
import Flow8.DevosSeed.SeedExtraction
import Flow8.DevosSeed.SubgraphBalance

/-! Removable circuit interface in the signed shrubbery definitions. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

theorem circuitShore_of_circuitOn {A C : Finset E} {X : Finset V}
    (hc : G.CircuitOn C X) (hA : C ⊆ A) : G.CircuitShore A C X := by
  refine ⟨?_, ?_⟩
  · intro e he
    have hp := (G.mem_edgesInside.mp (hc.inside he)).2
    exact Finset.mem_filter.mpr ⟨hA he,hp⟩
  · intro v hv
    rw [G.supportDegree_eq_subgraphDegree]
    exact hc.degree v hv

theorem connectedOn_reachable {C : Finset E} {X : Finset V} (hC : G.ConnectedOn C X)
    {r v : V} (hr : r ∈ X) (hv : v ∈ X) :
    (G.underlyingOn (↑C : Set E)).Reachable v r := by
  let incl : ((G.underlyingOn (↑C : Set E)).induce (↑X : Set V)) →g
        G.underlyingOn (↑C : Set E) :=
    ⟨Subtype.val, id⟩
  exact (hC.preconnected ⟨v,hv⟩ ⟨r,hr⟩).map incl

theorem negativeChords_switchBy_eq_incompatibleInside {A C : Finset E} {X : Finset V}
    (s : V → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1) (hc : ∀ e ∈ C, G.compatible s e) :
    (G.switchBy s).negativeChords A C X = G.incompatibleInside A X s := by
  classical
  ext e
  have hpos := G.compatible_iff_switchBy_positive s hs e
  change (e ∈ ((G.switchBy s).chordSupport A C X).filter (G.switchBy s).negative) ↔ _
  unfold incompatibleInside
  simp only [Finset.mem_filter, chordSupport, Finset.mem_sdiff, insideSupport,
    G.mem_edgesInside]
  change (((e ∈ A ∧ G.vertex e false ∈ X ∧ G.vertex e true ∈ X) ∧ e ∉ C) ∧
    (G.switchBy s).negative e) ↔ (e ∈ A ∧ G.vertex e false ∈ X ∧ G.vertex e true ∈ X) ∧
    ¬ G.compatible s e
  constructor
  · rintro ⟨⟨he,_⟩,hn⟩
    exact ⟨he, fun h => hpos.mp h hn⟩
  · rintro ⟨he,hn⟩
    exact ⟨⟨he,fun hc' => hn (hc e hc')⟩, Classical.not_not.mp (fun hp => hn (hpos.mpr hp))⟩

/-- The balanced removable circuit extension with the switch exposed.
The old watering is preserved literally even on the original bidirection. -/
theorem watering_extend_switchable [Fintype V]
    {A C : Finset E} {X : Finset V} (hc : G.CircuitOn C X) (hA : C ⊆ A)
    (w : G.WateringOn (G.outsideSupport A X))
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3)
    (s : V → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1)
    (hcomp : ∀ e ∈ C, G.compatible s e)
    (hrem : 2 ≤ (G.incompatibleInside A X s).card +
      (X.filter fun v => G.subgraphDegree A v = 2).card) :
    ∃ f : G.WateringOn A, (∀ e ∈ G.outsideSupport A X, f.two e = w.two e ∧ f.three e = w.three e) ∧
      f.binarySupport = w.binarySupport ∪ C := by
  classical
  let K := G.switchBy s
  have hj₀ := G.circuitShore_of_circuitOn hc hA
  have hj : K.CircuitShore A C X := ⟨hj₀.cycle_internal, hj₀.internal_degree⟩
  let ww : K.WateringOn (K.outsideSupport A X) := WateringOn.switchBy G w s hs
  have hd : ∀ v, K.supportDegree A v ≤ 3 := by
    intro v
    change G.supportDegree A v ≤ 3
    rw [G.supportDegree_eq_subgraphDegree]
    exact hmax v
  have hp : ∀ e ∈ C, ¬ K.negative e := fun e he =>
    (G.compatible_iff_switchBy_positive s hs e).mp (hcomp e he)
  obtain ⟨r,hr⟩ := hc.nonempty
  have hR (v : V) (hv : v ∈ X) : (K.underlyingOn (↑C : Set E)).Reachable v r :=
    G.connectedOn_reachable hc.connected hr hv
  have hN : 2 ≤ (K.negativeChords A C X).card + (K.degreeTwoShore A X).card := by
    change 2 ≤ ((G.switchBy s).negativeChords A C X).card + (G.degreeTwoShore A X).card
    rw [G.negativeChords_switchBy_eq_incompatibleInside s hs hcomp]
    simpa [degreeTwoShore, G.supportDegree_eq_subgraphDegree] using hrem
  obtain ⟨f, hf, hf'⟩ := K.watering_extend_positive hj ww hd hp r hR hN
  refine ⟨WateringOn.unswitchBy G s hs f, ?_, ?_⟩
  · intro e he
    have h := hf e (show e ∈ K.outsideSupport A X from he)
    simpa [ww, WateringOn.switchBy, WateringOn.unswitchBy] using h
  · simpa [ww, WateringOn.binarySupport, WateringOn.switchBy, WateringOn.unswitchBy] using hf' 

/-- The binary-support identity gives additivity of the negative parity,
as needed in the structural induction. -/
theorem watering_extended_parity {A C : Finset E} {X : Finset V}
    (J : G.CircuitShore A C X) (w : G.WateringOn (G.outsideSupport A X))
    (f : G.WateringOn A) (h : f.binarySupport = w.binarySupport ∪ C) :
    G.negativeParityOn f.binarySupport =
      G.negativeParityOn w.binarySupport + G.negativeParityOn C := by
  rw [h]
  apply G.negativeParityOn_union
  apply Finset.disjoint_left.mpr
  intro e he hC
  exact J.not_mem_outside hC (w.binarySupport_subset he)

/-- A removable circuit in the paper's terminology: unbalanced, or balanced
with at least two free chord or degree-two contributions. -/
def RemovableCircuitOn (A C : Finset E) (X : Finset V) : Prop :=
  C ⊆ A ∧ G.CircuitOn C X ∧
  (¬ G.BalancedOn C ∨ ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧
    (∀ e ∈ C, G.compatible s e) ∧ 2 ≤ (G.incompatibleInside A X s).card +
      (X.filter fun v => G.subgraphDegree A v = 2).card)

/-- Theorem 6.11: a watering of the graph outside a removable circuit
extends exactly as stated, with the old binary support enlarged by the circuit. -/
theorem watering_extend_removable [Fintype V]
    {A C : Finset E} {X : Finset V} (hc : G.RemovableCircuitOn A C X)
    (w : G.WateringOn (G.outsideSupport A X))
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ f : G.WateringOn A, (∀ e ∈ G.outsideSupport A X, f.two e = w.two e ∧ f.three e = w.three e) ∧
      f.binarySupport = w.binarySupport ∪ C := by
  rcases hc with ⟨hA,hC,h⟩
  rcases h with h | ⟨s,hs,hcomp,hn⟩
  · refine G.watering_extend_unbalanced (G.circuitShore_of_circuitOn hC hA) w
      (by simpa [G.supportDegree_eq_subgraphDegree] using hmax) ?_
    exact G.opposite_lift_of_not_balancedOn hC.inside hC.connected h
  · exact G.watering_extend_switchable hC hA w hmax s hs hcomp hn

end Flow8.SignedGraph
