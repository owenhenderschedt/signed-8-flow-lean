import Flow8.DevosSeed.ClaimNineObstruction
import Flow8.DevosSeed.StructureInterval

/-! Claims 9 and 10's lifted-cycle contradictions. The sign and the local
resources are checked separately from the choice of perimeter arcs. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F L : Finset E} {X : Finset (G.supportComponent B)}

lemma supportFibre_eq_singleton_of_small {k : G.supportComponent B} {v : V}
    (hv : G.supportComponentOf B v = k) (h : ¬ 2 ≤ (G.supportFibre B k).card) :
    G.supportFibre B k = {v} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨G.mem_supportFibre.mpr hv,?_⟩
  intro w hw
  by_contra hn
  exact h (Finset.one_lt_card.mpr ⟨w,hw,v,G.mem_supportFibre.mpr hv,hn⟩)

/-- If the endpoints of a negative edge are visited, either a nontrivial
endpoint fibre can pay for the resource, or the edge itself is a chord.
Both possible keys are confined to that edge's endpoint pair. -/
lemma negative_edge_resource_of_positive_perimeter {e : E} (he : e ∈ A) (hNeg : G.negative e)
    (hX : ∀ b, G.supportComponentOf B (G.vertex e b) ∈ X) :
    ∃ k : ↥X, (∃ b, k.val = G.supportComponentOf B (G.vertex e b)) ∧
      G.LiftResource A B X (fun _ => 1) k := by
  classical
  let q := G.supportComponentOf B
  let k : ↥X := ⟨q (G.vertex e false), hX false⟩
  let j : ↥X := ⟨q (G.vertex e true), hX true⟩
  by_cases hK : 2 ≤ (G.supportFibre B k).card
  · exact ⟨k,⟨false,rfl⟩,Or.inl hK⟩
  by_cases hJ : 2 ≤ (G.supportFibre B j).card
  · exact ⟨j,⟨true,rfl⟩,Or.inl hJ⟩
  have hIn : ¬ G.compatible (fun _ => 1) e := by
    unfold compatible negative at *
    cases hf : G.outward e false <;> cases ht : G.outward e true <;> simp [sign,hf,ht] at hNeg ⊢
  exact ⟨k,⟨false,rfl⟩,Or.inr (Or.inr
    ⟨e,he,G.supportFibre_eq_singleton_of_small rfl hK,
      j,G.supportFibre_eq_singleton_of_small rfl hJ,hIn⟩)⟩

/-- At most one negative link can be unsubdivided. Two such links would
supply two resources to the (positive) perimeter. -/
theorem MinimalBadWatering.no_two_direct_negative_perimeter_chords
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hA : B ∪ F = A) (hBF : Disjoint B F) (hLF : L ⊆ F)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hBBr : G.BridgelessOn B) (hBP : ∀ e ∈ B, ¬ G.negative e)
    (hMax : ∀ k, (G.supportQuotient B F).subgraphDegree Finset.univ k ≤ 3)
    (hC : (G.supportQuotient B L).CircuitOn Finset.univ X)
    (hPos : ∀ e ∈ L, ¬ G.negative e)
    (hHit : ∀ f : ↥F, G.negative f.val → ∃ (e : ↥F) (b : Bool),
      (G.supportQuotient B F).SameCycleCoordinate Finset.univ f e ∧
        (G.supportQuotient B F).vertex e b ∈ X)
    {e f : E} (he : e ∈ A) (hf : f ∈ A) (hEN : G.negative e) (hFN : G.negative f)
    (hE : ∀ b, G.supportComponentOf B (G.vertex e b) ∈ X)
    (hTE : ∀ b, G.supportComponentOf B (G.vertex f b) ∈ X)
    (hSep : ∀ b c, G.supportComponentOf B (G.vertex e b) ≠ G.supportComponentOf B (G.vertex f c)) : False := by
  classical
  obtain ⟨k,⟨b,hk⟩,hKR⟩ := G.negative_edge_resource_of_positive_perimeter he hEN hE
  obtain ⟨j,⟨c,hj⟩,hJR⟩ := G.negative_edge_resource_of_positive_perimeter hf hFN hTE
  have hne : k ≠ j := fun h => hSep b c (hk.symm.trans ((congrArg Subtype.val h).trans hj))
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  have hComp : ∀ e : ↥L, (G.supportQuotient B L).compatible (fun _ => 1) e := by
    intro e
    exact ((G.supportQuotient B L).compatible_of_ports (fun _ => 1) e (Or.inl ⟨rfl,rfl⟩)).mpr
      (if_neg (hPos e.val e.property) ▸ rfl)
  have hP : G.negativeParityOn L = 0 := by
    rw [G.negativeParityOn_eq_sum]
    exact Finset.sum_eq_zero (fun e he => by simp only [hPos e he,if_false])
  exact bad.no_lifted_balanced_circuit_with_resources G hA hBF hLF hF hBBr hBP hMax hC
    (fun _ => 1) (fun _ => Or.inl rfl) hComp hP hHit hne hKR hJR

/-- An even-parity quotient circuit through two singleton degree-two
fibres, cutting off all negative links, is impossible. -/
theorem MinimalBadWatering.no_two_degreeTwo_fibres_on_parity_even_circuit
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hA : B ∪ F = A) (hBF : Disjoint B F) (hLF : L ⊆ F)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hBBr : G.BridgelessOn B) (hBP : ∀ e ∈ B, ¬ G.negative e)
    (hMax : ∀ k, (G.supportQuotient B F).subgraphDegree Finset.univ k ≤ 3)
    (hC : (G.supportQuotient B L).CircuitOn Finset.univ X)
    (hParity : G.negativeParityOn L = 0)
    (hHit : ∀ f : ↥F, G.negative f.val → ∃ (e : ↥F) (b : Bool),
      (G.supportQuotient B F).SameCycleCoordinate Finset.univ f e ∧
        (G.supportQuotient B F).vertex e b ∈ X)
    {k j : ↥X} (hSep : k ≠ j)
    (hK : ∃ v, G.supportFibre B k = {v} ∧ G.subgraphDegree A v = 2)
    (hJ : ∃ v, G.supportFibre B j = {v} ∧ G.subgraphDegree A v = 2) : False := by
  classical
  let Q := G.supportQuotient B L
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  have hBal : Q.BalancedOn Finset.univ := by
    by_contra hn
    have hOne := hC.negativeParity_one_of_unbalanced Q hn
    rw [G.negativeParityOn_quotient_univ B L, hParity] at hOne
    exact zero_ne_one hOne
  obtain ⟨s,hs,hC⟩ := hBal
  exact bad.no_lifted_balanced_circuit_with_resources G hA hBF hLF hF hBBr hBP hMax ‹_›
    s hs (fun e => hC e (Finset.mem_univ _)) hParity hHit hSep (Or.inr (Or.inl hK)) (Or.inr (Or.inl hJ))

end Flow8.SignedGraph
