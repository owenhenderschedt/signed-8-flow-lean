import Flow8.DevosSeed.WateringMinimal
import Flow8.DevosSeed.Theta

/-! The concrete specialization of the watering target to the witnesses used
in DeVos et al.  The removable-circuit exclusions now mention unbalanced
thetas literally. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

/-- The parity-switching witness from Lemma 6.13. -/
def WateringWitnessOn (A : Finset E) : Prop :=
  G.UnbalancedThetaOn A ∨ G.NegativeLoopOn A

theorem WateringWitnessOn.mono {A B : Finset E}
    (hA : G.WateringWitnessOn A) (hAB : A ⊆ B) : G.WateringWitnessOn B := by
  rcases hA with hTheta | ⟨e,he,hEnds,hNeg⟩
  · exact Or.inl (G.unbalancedThetaOn_mono hAB hTheta)
  · exact Or.inr ⟨e,hAB he,hEnds,hNeg⟩

@[simp] theorem not_wateringWitnessOn_empty : ¬ G.WateringWitnessOn (∅ : Finset E) := by
  rintro (⟨C,X,hC,hCircuit,_⟩ | ⟨e,he,_,_⟩)
  · have hNil : C = ∅ := Finset.subset_empty.mp hC
    obtain ⟨v,hv⟩ := hCircuit.nonempty
    have hDeg := hCircuit.degree v hv
    simp [hNil,subgraphDegree] at hDeg
  · exact Finset.notMem_empty _ he

namespace MinimalBadWatering

variable {G} {A C : Finset E} {X : Finset V} {t : Option (ZMod 2)} {p : ZMod 2}

/-- The actual minimal bad target always has at least one selected edge. -/
theorem nonempty_of_theta_selector (h : G.MinimalBadWatering G.WateringWitnessOn A t) :
    A.Nonempty := h.nonempty G.not_wateringWitnessOn_empty

/-- A prescribed parity target of a minimal bad object, in the absence
of negative loops, requires an unbalanced theta. -/
theorem hasTheta_of_some_of_no_negativeLoop
    (h : G.MinimalBadWatering G.WateringWitnessOn A (some p))
    (hLoop : ¬ G.NegativeLoopOn A) : G.UnbalancedThetaOn A :=
  ((wateringTargetAllowed_some G.WateringWitnessOn A p).mp h.allowed).resolve_right hLoop

/-- Claim 2(1), with the negative-loop exclusion made explicit. -/
theorem no_removable_of_no_theta_of_no_negativeLoop
    [Fintype V] (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hTheta : ¬ G.UnbalancedThetaOn A) (hLoop : ¬ G.NegativeLoopOn A) :
    ¬ G.RemovableCircuitOn A C X :=
  h.no_removable_of_not_special (fun hw => hw.elim hTheta hLoop)

/-- Claim 2(2a) for the actual theta witness. -/
theorem no_removable_of_theta_outside
    [Fintype V] (h : G.MinimalBadWatering G.WateringWitnessOn A (some p))
    (hTheta : G.UnbalancedThetaOn (G.outsideSupport A X)) :
    ¬ G.RemovableCircuitOn A C X :=
  h.no_removable_of_special_outside (Or.inl hTheta)

/-- Classify any removable circuit in the prescribed-parity case.
It leaves no theta outside and cannot leave a balanced outside whenever
the sign of the circuit itself hits the target. -/
theorem removable_constraints
    [Fintype V] (h : G.MinimalBadWatering G.WateringWitnessOn A (some p))
    (hC : G.RemovableCircuitOn A C X) :
    ¬ G.UnbalancedThetaOn (G.outsideSupport A X) ∧
      (G.BalancedOn (G.outsideSupport A X) → G.negativeParityOn C ≠ p) :=
  ⟨fun hTheta => h.no_removable_of_theta_outside hTheta hC,
    fun hBal hEq => h.no_removable_of_balanced_outside hBal hEq hC⟩

end MinimalBadWatering

end Flow8.SignedGraph
