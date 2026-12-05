import Flow8.DevosSeed.EndgameReduction
import Flow8.DevosSeed.LLZInitialRim
import Flow8.DevosSeed.LLZNormalize
import Flow8.DevosSeed.SubdivisionAttachments

/-! The only external mathematical proposition in this checker is the
ordered weak-linkage theorem in the displayed input. All signed
reductions and the contradiction after linkage are proved. -/
namespace Flow8

open SignedGraph
open DevosSeed.LinkageObstruction

universe u

/-- Subdivision preserves the signed circular and attachment data. -/
theorem subdivisionRimStep {V E : Type u} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : SignedGraph V E) (k : ℕ) :
    InitialFibreRim.SubdivisionRimStep G k := by
  classical
  intro B F e S D h
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  letI : Fintype (G.supportComponent (B.erase e)) := Fintype.ofFinite _
  exact ⟨S.liftSignedRim D,S.nonInterlacingAttachments_liftSignedRim D h⟩

theorem multiNegativeEndgame_of_ordered_weak_linkage
    (hLLZ : LuLuoZhangMultiplePairs.{u}) : DeVosMultiNegativeEndgame.{u} := by
  intro V E _ _ _ _ G A bad hm hNo hN
  obtain ⟨B,F,⟨M⟩⟩ := G.exists_initialFibreRim_of_multiplePairs hLLZ bad hm hNo hN
  have hStep : InitialFibreRim.BridgeRestoreStep G A (G.negCount A) := InitialFibreRim.bridgeRestoreStep_of_subdivision bad.bridgelessOn
    (subdivisionRimStep G (G.negCount A))
  obtain ⟨B',F',N,hNon⟩ := InitialFibreRim.normalize_of_step hStep M
  exact N.contradiction_of_nonInterlacing bad hN hNon

theorem deVosBalancedSix_of_ordered_weak_linkage
    (hLLZ : LuLuoZhangMultiplePairs.{u}) : DeVosBalancedSix.{u} :=
  deVosBalancedSix_of_multiNegativeEndgame (multiNegativeEndgame_of_ordered_weak_linkage hLLZ)

theorem eightFlow_of_ordered_weak_linkage
    (hLLZ : LuLuoZhangMultiplePairs.{u}) : EightFlowTheorem.{u} :=
  eightFlow_of_multiNegativeEndgame (multiNegativeEndgame_of_ordered_weak_linkage hLLZ)

end Flow8

#print axioms Flow8.deVosBalancedSix_of_ordered_weak_linkage
#print axioms Flow8.eightFlow_of_ordered_weak_linkage
