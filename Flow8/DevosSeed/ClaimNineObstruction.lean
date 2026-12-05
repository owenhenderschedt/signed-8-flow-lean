import Flow8.DevosSeed.ClaimNineDegreeTwo

/-! The two forbidden kinds of contracted circuit used in Claim 9.
The certificate records resource locations so they cannot coincide
under lifting. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F L : Finset E} {X : Finset (G.supportComponent B)}

lemma parity_route_lift_of_positive_fibres (R : ∀ k : ↥X, G.QuotientRoute B L k)
    (hBF : Disjoint B L) (hBP : ∀ e ∈ B, ¬ G.negative e) :
    G.negativeParityOn (G.routeEdges R ∪ L) = G.negativeParityOn L := by
  rw [G.negativeParityOn_union (hBF.mono_left (G.routeEdges_subset R))]
  suffices G.negativeParityOn (G.routeEdges R) = 0 by rw [this,zero_add]
  rw [G.negativeParityOn_eq_sum]
  exact Finset.sum_eq_zero (fun e he => by simp only [hBP e (G.routeEdges_subset R he),if_false])

/-- Either of these resources can be claimed when lifting a circuit.
One arises at a marked fibre, the other at a negative parallel shortcut
between two singleton, visited fibres. -/
def LiftResource (A B : Finset E) (X : Finset (G.supportComponent B))
    (s : G.supportComponent B → ℤ) (k : ↥X) : Prop :=
  (2 ≤ (G.supportFibre B k).card) ∨
  (∃ v : V, G.supportFibre B k = {v} ∧ G.subgraphDegree A v = 2) ∨
  (∃ e ∈ A, G.supportFibre B k = {G.vertex e false} ∧
    ∃ j : ↥X, G.supportFibre B j = {G.vertex e true} ∧ ¬ G.compatible (s ∘ G.supportComponentOf B) e)

/-- A balanced quotient circuit whose traversed fibres supply two
distinct resources cannot occur in a minimal bad watering. -/
theorem MinimalBadWatering.no_lifted_balanced_circuit_with_resources
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hA : B ∪ F = A) (hBF : Disjoint B F) (hLF : L ⊆ F)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hBBr : G.BridgelessOn B) (hBP : ∀ e ∈ B, ¬ G.negative e)
    (hMax : ∀ k, (G.supportQuotient B F).subgraphDegree Finset.univ k ≤ 3)
    (hC : (G.supportQuotient B L).CircuitOn Finset.univ X)
    (s : G.supportComponent B → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1)
    (hComp : ∀ e : ↥L, (G.supportQuotient B L).compatible s e)
    (hParity : G.negativeParityOn L = 0)
    (hHit : ∀ f : ↥F, G.negative f.val → ∃ (e : ↥F) (b : Bool),
      (G.supportQuotient B F).SameCycleCoordinate Finset.univ f e ∧
        (G.supportQuotient B F).vertex e b ∈ X)
    {k j : ↥X} (hj : k ≠ j) (hkR : G.LiftResource A B X s k) (hjR : G.LiftResource A B X s j) : False := by
  classical
  let q := G.supportComponentOf B
  let t := s ∘ q
  let wants (i : ↥X) := (i = k ∨ i = j) ∧ 2 ≤ (G.supportFibre B i).card
  have sel (i : ↥X) : ∃ R : G.QuotientRoute B L i, wants i →
      ∃ v ∈ R.walk.vertices, G.subgraphDegree A v = 2 := by
    obtain ⟨R⟩ := G.exists_quotientRoute B L i (hC.degree _ i.property)
    by_cases hi : wants i
    · obtain ⟨T,v,hv,hvD⟩ := R.exists_through_degreeTwo_of_positive_fibre G bad hA hBF hLF hF hBBr hBP (hMax i) hi.2
      exact ⟨T,fun _ => ⟨v,hv,hvD⟩⟩
    · exact ⟨R,fun h => (hi h).elim⟩
  choose R hR using sel
  let Y := G.routeCarrier R
  let K := G.routeEdges R ∪ L
  have hCir := G.circuitOn_of_routes R hC (hBF.mono_right hLF)
  have hS := G.compatible_route_union R s hBP hComp
  have hKA : K ⊆ A := by
    rw [← hA]
    exact Finset.union_subset_union (G.routeEdges_subset R) hLF
  have hBal := G.balanced_outside_of_negative_paths_meet_routes R hC hA hBF hLF hF hBP hMax hHit
  have hP := (G.parity_route_lift_of_positive_fibres R (hBF.mono_right hLF) hBP).trans hParity
  let D := Y.filter (fun x => G.subgraphDegree A x = 2)
  let N := G.incompatibleInside A Y t
  have singleton_visit (i : ↥X) (v : V) (h : G.supportFibre B i = {v}) : v ∈ Y ∧ q v = i := by
    let a := G.atVertex (R i).p₀
    have ha := (R i).confined _ (R i).walk.start_mem_vertices
    have hv : a = v := Finset.mem_singleton.mp (h ▸ G.mem_supportFibre.mpr ha)
    exact ⟨hv ▸ G.mem_routeCarrier.mpr ⟨i,(R i).walk.start_mem_vertices⟩,hv ▸ ha⟩
  have item (i : ↥X) (hi : i = k ∨ i = j) (hRes : G.LiftResource A B X s i) :
      (∃ x ∈ D, q x = i) ∨ (∃ e ∈ N, q (G.vertex e false) = i) := by
    rcases hRes with h | ⟨v,hv,hvD⟩ | ⟨e,he,h₀,i',h₁,hComp⟩
    · obtain ⟨v,hv,hvD⟩ := hR i ⟨hi,h⟩
      exact Or.inl ⟨v,Finset.mem_filter.mpr ⟨G.mem_routeCarrier.mpr ⟨i,hv⟩,hvD⟩,(R i).confined _ hv⟩
    · obtain ⟨hm,hq⟩ := singleton_visit i v hv
      exact Or.inl ⟨v,Finset.mem_filter.mpr ⟨hm,hvD⟩,hq⟩
    · obtain ⟨hm,hq⟩ := singleton_visit i _ h₀
      obtain ⟨hm',_⟩ := singleton_visit i' _ h₁
      exact Or.inr ⟨e,Finset.mem_filter.mpr ⟨G.mem_edgesInside.mpr ⟨he,hm,hm'⟩,hComp⟩,hq⟩
  have hn : 2 ≤ N.card + D.card := by
    rcases item k (Or.inl rfl) hkR with ⟨v,hv,hvk⟩ | ⟨e,he,hek⟩ <;>
      rcases item j (Or.inr rfl) hjR with ⟨w,hw,hwj⟩ | ⟨f,hf,hfj⟩
    · have hne : v ≠ w := fun h => hj (Subtype.ext (hvk.symm.trans ((congrArg q h).trans hwj)))
      have h := Finset.one_lt_card.mpr ⟨v,hv,w,hw,hne⟩
      omega
    · have h := Finset.card_pos.mpr ⟨v,hv⟩
      have h' := Finset.card_pos.mpr ⟨f,hf⟩
      omega
    · have h := Finset.card_pos.mpr ⟨e,he⟩
      have h' := Finset.card_pos.mpr ⟨w,hw⟩
      omega
    · have hne : e ≠ f := fun h => hj (Subtype.ext (hek.symm.trans
        ((congrArg (fun e => q (G.vertex e false)) h).trans hfj)))
      have h := Finset.one_lt_card.mpr ⟨e,he,f,hf,hne⟩
      omega
  have hRem : G.RemovableCircuitOn A K Y := ⟨hKA,hCir,Or.inr ⟨t,fun v => hs (q v),hS,hn⟩⟩
  exact bad.no_removable_of_balanced_outside hBal hP hRem

end Flow8.SignedGraph
