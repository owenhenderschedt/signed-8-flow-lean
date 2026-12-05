import Flow8.DevosSeed.LLZFinalLoopless
import Flow8.DevosSeed.LLZFinalDegree
import Flow8.DevosSeed.ClaimNineRim

/-! The signed quotient contains the exact input to the final shrubbery
argument. The last normalization premise is made explicit: the fibres
of the chosen contraction contain no positive bridge. -/
namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)
variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

noncomputable def positiveFibreRim
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hk : 2 ≤ k) (hF : Function.Injective F)
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e)
    (hBr : G.BridgelessOn (Q.contracted M)) :
    G.PositiveFibreRim A (Q.contracted M) (Q.retained M) k where
  cover := Q.contracted_union_retained M
  disjoint := Q.contracted_disjoint_retained M
  proper_edges := fun e he => Q.final_quotient_loopless F hNeg M bad hk hAll ⟨e,he⟩
  fibre_bridgeless := hBr
  fibre_positive := Q.contracted_positive M
  quotient_subcubic := Q.final_quotient_subcubic F hNeg M bad hAll
  layout := Q.signedRim F hNeg M bad hk hF hAll

end Flow8.SignedGraph.PositiveBridgeReduction
