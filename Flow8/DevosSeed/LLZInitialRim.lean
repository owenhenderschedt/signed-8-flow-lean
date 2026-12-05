import Flow8.DevosSeed.LLZInitialAttachments
import Flow8.DevosSeed.InitialFibreRim

/-! Supply the fully checked initial signed quotient from an ordered
weak-linkage minor. No bridge-fibre normalization is assumed. -/
namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E}

namespace PositiveBridgeReduction

variable (Q : G.PositiveBridgeReduction A)
variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

noncomputable def initialFibreRim
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hk : 2 ≤ k) (hF : Function.Injective F)
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e) :
    G.InitialFibreRim A (Q.contracted M) (Q.retained M) k where
  cover := Q.contracted_union_retained M
  disjoint := Q.contracted_disjoint_retained M
  proper_edges := fun e he => Q.final_quotient_loopless F hNeg M bad hk hAll ⟨e,he⟩
  fibre_positive := Q.contracted_positive M
  quotient_subcubic := Q.final_quotient_subcubic F hNeg M bad hAll
  layout := Q.signedRim F hNeg M bad hk hF hAll
  nonInterlacing := by
    letI : Fintype (G.supportComponent (Q.contracted M)) := Fintype.ofFinite _
    exact Q.signedRim_nonInterlacing_attachments F hNeg M bad hk hF hAll

end PositiveBridgeReduction

theorem exists_initialFibreRim_of_multiplePairs
    (hLLZ : LuLuoZhangMultiplePairs.{u})
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hm : G.IsMinimumSignatureOn A) (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hN : 2 ≤ G.negCount A) :
    ∃ B F, Nonempty (G.InitialFibreRim A B F (G.negCount A)) := by
  obtain ⟨f,hF,hNeg,hAll⟩ := G.exists_negative_enumeration A
  obtain ⟨Q⟩ := G.exists_positiveBridgeReduction bad hm hNo hN
  obtain ⟨M⟩ :=
    Q.orderedMinor_of_multiplePairs hLLZ hN bad.shrubbery.subcubic hNo f hF hNeg
  exact ⟨Q.contracted M,Q.retained M,⟨Q.initialFibreRim f hNeg M bad hN hF hAll⟩⟩

end Flow8.SignedGraph
