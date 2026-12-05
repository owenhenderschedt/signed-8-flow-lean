import Flow8.DevosSeed.LLZPrecontraction

/-! Assemble the positive-core hypotheses of the multiple weak
two-linkage theorem. Choices of original negative labels are explicit. -/
namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed

set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E}

noncomputable def terminals (Q : G.PositiveBridgeReduction A) {k : ℕ}
    (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val) : PairTerminals (↥Q.core) k :=
  fun a => Q.quotient.vertex (Q.liftNegative (F a.1) (hNeg a.1)) a.2

theorem positive_degree_at_terminal (Q : G.PositiveBridgeReduction A) {k : ℕ}
    (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val) (a : Fin k × Bool) :
    Q.quotient.subgraphDegree (Q.quotient.positiveOn Finset.univ) (Q.terminals F hNeg a) ≤ 2 := by
  classical
  let v := Q.terminals F hNeg a
  let e := Q.liftNegative (F a.1) (hNeg a.1)
  let P := Q.quotient.positiveOn Finset.univ
  have hE : e ∉ P := fun he => (Q.quotient.mem_positiveOn.mp he).2 (hNeg a.1)
  have hDis : Disjoint P {e} := (Finset.disjoint_singleton_left.mpr hE).symm
  have h := Q.quotient.subgraphDegree_le_degree (P ∪ {e}) v
  rw [Q.quotient.subgraphDegree_union hDis] at h
  have hP : 0 < Q.quotient.subgraphDegree {e} v :=
    Q.quotient.subgraphDegree_pos_of_endpoint (Finset.mem_singleton_self e) a.2
  have hCub := Q.subcubic v
  change Q.quotient.degree v ≤ 3 at hCub
  change Q.quotient.subgraphDegree P v ≤ 2
  omega

theorem positive_twoConnected (Q : G.PositiveBridgeReduction A) {k : ℕ}
    (hk : 2 ≤ k) (F : Fin k → ↥A) (hF : Function.Injective F)
    (hNeg : ∀ i, G.negative (F i).val) :
    Linkage.TwoConnected
      (Q.quotient.underlyingOn (↑(Q.quotient.positiveOn Finset.univ) :
        Set ↥(G.bridgeRetained A))) := by
  classical
  rw [Q.pos_underlying]
  have ht : Function.Injective (Q.terminals F hNeg) := Q.terminal_injective F hF hNeg
  have hCO := Fintype.card_le_of_injective (Q.terminals F hNeg) ht
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] at hCO
  have hCore (v : V) : G.subgraphDegree (G.positiveCycleCore A) v ≤ 3 := by
    by_cases hv : v ∈ Q.core
    · have hLe := G.subgraphDegree_mono
        (show G.positiveCycleCore A ⊆ A from fun f hf =>
          (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp hf).1).1) v
      have hDeg := Q.degree_eq ⟨v,hv⟩
      have hMax := Q.subcubic ⟨v,hv⟩
      change Q.quotient.degree ⟨v,hv⟩ ≤ 3 at hMax
      change Q.quotient.degree ⟨v,hv⟩ = G.subgraphDegree A v at hDeg
      omega
    · have h0 : G.subgraphDegree (G.positiveCycleCore A) v = 0 := by
        by_contra hN
        obtain ⟨⟨e,b⟩,he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hN)
        obtain ⟨hm,heq⟩ := Finset.mem_filter.mp he
        have heC := (Finset.mem_product.mp hm).1
        have hf := (G.mem_edgesInside.mp (Q.core_inside heC)).2
        change G.vertex e b = v at heq
        cases b
        · exact hv (heq ▸ hf.1)
        · exact hv (heq ▸ hf.2)
      omega
  exact G.twoConnected_of_bridgelessOn Q.core_inside Q.core_conn (by omega) hCore
    (G.positiveCycleCore_bridgeless A)

theorem no_weakPositiveLinks (Q : G.PositiveBridgeReduction A) {k : ℕ}
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (F : Fin k → ↥A) (hF : Function.Injective F) (hNeg : ∀ i, G.negative (F i).val) :
    ¬ HasWeakTwoLinks Q.quotient (Q.quotient.positiveOn Finset.univ) (Q.terminals F hNeg) := by
  intro hL
  have hV := vertexDisjointTwoLinks_of_weakLinks Q.quotient
    (Q.terminal_injective F hF hNeg) (fun v =>
      (Q.quotient.subgraphDegree_le_degree (Q.quotient.positiveOn Finset.univ) v).trans (Q.subcubic v))
    (Q.positive_degree_at_terminal F hNeg) hL
  have hW := SupportContraction.weakPositiveLinks_of_vertexDisjointTwoLinks
    Q.contraction (fun e _ he => Q.deleted_positive e he) (T := fun a =>
      (G.activeGraph A).vertex (F a.1) a.2) hV
  exact G.activeGraph_no_weakPositiveLinks hMax hNo F hF hNeg hW

/-- A direct invocation of the precisely stated external linkage
principle after the checked positive-core pre-contraction. -/
theorem orderedMinor_of_multiplePairs (Q : G.PositiveBridgeReduction A)
    (hLLZ : LuLuoZhangMultiplePairs.{u}) {k : ℕ}
    (hk : 2 ≤ k) (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (F : Fin k → ↥A) (hF : Function.Injective F) (hNeg : ∀ i, G.negative (F i).val) :
    Nonempty (OrderedPairMinor Q.quotient (Q.quotient.positiveOn Finset.univ) (Q.terminals F hNeg)) :=
  hLLZ ↥Q.core ↥(G.bridgeRetained A) Q.quotient (Q.quotient.positiveOn Finset.univ)
    k (Q.terminals F hNeg) hk (Q.positive_twoConnected hk F hF hNeg)
    (Q.terminal_injective F hF hNeg) (Q.no_weakPositiveLinks hMax hNo F hF hNeg)

end Flow8.SignedGraph.PositiveBridgeReduction
