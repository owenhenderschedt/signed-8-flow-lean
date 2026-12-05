import Flow8.DevosSeed.LLZConditional
import Flow8.DevosSeed.LLZNormalizeComplete

/-! Only subcubic, loopless positive cores with degree-two terminal
incidences reach the unsigned ordered-linkage problem in this proof. -/

namespace Flow8.DevosSeed.LinkageObstruction

universe u

def SubcubicOrderedPairs : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Flow8.SignedGraph V E) (A : Finset E) (k : ℕ) (T : PairTerminals V k),
    2 ≤ k →
    Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
    (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree A v ≤ 3) →
    Function.Injective T →
    (∀ p, G.subgraphDegree A (T p) ≤ 2) →
    ¬ HasWeakTwoLinks G A T → Nonempty (OrderedPairMinor G A T)

def SubcubicOrderedTwoPair : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Flow8.SignedGraph V E) (A : Finset E) (T : PairTerminals V 2),
    Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
    (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree A v ≤ 3) →
    Function.Injective T →
    (∀ p, G.subgraphDegree A (T p) ≤ 2) →
    ¬ HasWeakTwoLinks G A T → Nonempty (OrderedPairMinor G A T)

end Flow8.DevosSeed.LinkageObstruction

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E}

/-- Exact input to weak linkage from DeVos et al.'s minimal bad object. -/
theorem exists_initialFibreRim_of_subcubicPairs
    (hLLZ : SubcubicOrderedPairs.{u})
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hm : G.IsMinimumSignatureOn A) (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hN : 2 ≤ G.negCount A) :
    ∃ B F, Nonempty (G.InitialFibreRim A B F (G.negCount A)) := by
  classical
  obtain ⟨f,hF,hNeg,hAll⟩ := G.exists_negative_enumeration A
  obtain ⟨Q⟩ := G.exists_positiveBridgeReduction bad hm hNo hN
  let K := Q.quotient
  have hLoop (e : ↥(G.bridgeRetained A)) (he : e ∈ Q.PosEdges) :
      K.vertex e false ≠ K.vertex e true := by
    intro h
    apply bad.loopless e.val.property
    exact (Q.posEdge_vertex_value e he false).symm.trans
      ((congrArg Subtype.val h).trans (Q.posEdge_vertex_value e he true))
  have hMax (v : ↥Q.core) : K.subgraphDegree Q.PosEdges v ≤ 3 :=
    (K.subgraphDegree_le_degree Q.PosEdges v).trans (Q.subcubic v)
  obtain ⟨M⟩ := hLLZ ↥Q.core ↥(G.bridgeRetained A) K Q.PosEdges (G.negCount A) (Q.terminals f hNeg)
    hN (Q.positive_twoConnected hN f hF hNeg) hLoop hMax
    (Q.terminal_injective f hF hNeg) (Q.positive_degree_at_terminal f hNeg)
    (Q.no_weakPositiveLinks bad.shrubbery.subcubic hNo f hF hNeg)
  exact ⟨_,_,⟨Q.initialFibreRim f hNeg M bad hN hF hAll⟩⟩

end Flow8.SignedGraph

namespace Flow8

open SignedGraph DevosSeed.LinkageObstruction
universe u

theorem deVosBalancedSix_of_subcubic_ordered_pairs
    (h : SubcubicOrderedPairs.{u}) : DeVosBalancedSix.{u} := by
  apply deVosBalancedSix_of_multiNegativeEndgame
  intro V E _ _ _ _ G A bad hm hNo hN
  obtain ⟨B,F,⟨M⟩⟩ := exists_initialFibreRim_of_subcubicPairs h bad hm hNo hN
  obtain ⟨_,_,N,hN'⟩ := M.normalize bad.bridgelessOn
  exact N.contradiction_of_nonInterlacing bad hN hN'

theorem eightFlow_of_subcubic_ordered_pairs (h : SubcubicOrderedPairs.{u}) : EightFlowTheorem.{u} :=
  eightFlow_of_deVos (deVosBalancedSix_of_subcubic_ordered_pairs h)

end Flow8
