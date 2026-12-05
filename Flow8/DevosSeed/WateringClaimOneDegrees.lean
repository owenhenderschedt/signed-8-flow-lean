import Flow8.DevosSeed.WateringClaimOne

/-! Loops and degree-at-most-two base cases in Claim 1. -/

namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

theorem supportDegree_eq_singleton_shores [Fintype V] (A : Finset E) (v : V) :
    G.supportDegree A v = 2 * (G.insideSupport A {v}).card + (G.borderSupport A {v}).card := by
  have h := G.sum_subgraphDegree_eq_inside_boundary A ({v} : Finset V)
  simpa [G.supportDegree_eq_subgraphDegree, insideSupport, edgesInside,
    G.borderSupport_eq_boundaryOn, Finset.sum_singleton] using h

namespace MinimalBadWatering

variable {G} {A : Finset E} {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
include bad
variable [Fintype V]

/-- Claim 1's loop exclusion also handles a lone negative loop, where any
parity is realizable. Positive loops are excluded in the repaired domain. -/
theorem loopless {e : E} (he : e ∈ A) : G.vertex e false ≠ G.vertex e true := by
  classical
  intro hloop
  let v := G.vertex e false
  let B := G.insideSupport A ({v} : Finset V)
  let D := G.outsideSupport A ({v} : Finset V)
  let K := G.borderSupport A ({v} : Finset V)
  have hB : e ∈ B := by simp [B,insideSupport,he,v,hloop]
  have hB1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨e,hB⟩
  have hmax := bad.shrubbery.subcubic v
  rw [← G.supportDegree_eq_subgraphDegree, G.supportDegree_eq_singleton_shores] at hmax
  change 2 * B.card + K.card ≤ 3 at hmax
  have hN := bad.no_single_cut ({v} : Finset V)
  change K.card ≠ 1 at hN
  have hK : K = ∅ := Finset.card_eq_zero.mp (by omega)
  have hD : D = ∅ := by
    by_contra hD'
    exact bad.no_empty_cut_split hK ⟨e,hB⟩ (Finset.nonempty_iff_ne_empty.mpr hD')
  have hA : A = B := by
    ext f
    constructor
    · intro hf
      have hn : f ∉ K := by simp [hK]
      have hh := G.ends_mem_iff_of_not_border hf hn false
      by_cases hf0 : G.vertex f false = v
      · have hv0 : G.vertex f false ∈ ({v} : Finset V) := by simp [hf0]
        have hv1 : G.vertex f true ∈ ({v} : Finset V) := hh.mp hv0
        exact Finset.mem_filter.mpr ⟨hf,hv0,hv1⟩
      · have hv0 : G.vertex f false ∉ ({v} : Finset V) := by simp [hf0]
        have hv1 : G.vertex f true ∉ ({v} : Finset V) := fun h => hv0 (hh.mpr h)
        have hD' : f ∈ D := Finset.mem_filter.mpr ⟨hf,hv0,hv1⟩
        rw [hD] at hD'
        exact (Finset.notMem_empty _ hD').elim
    · exact fun h => G.insideSupport_subset A {v} h
  have hA' : A = {e} := by
    have hg : B.card ≤ 1 := by omega
    have hs : ({e} : Finset E) ⊆ B := Finset.singleton_subset_iff.mpr hB
    exact hA.trans ((Finset.eq_of_subset_of_card_le hs (by simpa using hg)).symm)
  have hneg := bad.no_positive_loops e he hloop
  have hwrote : G.WateringTargetOn {e} t := by
    cases t with
    | none =>
      obtain ⟨w,_⟩ := G.watering_negative_loop e hloop hneg 0
      exact (G.wateringTargetOn_none_iff _).mpr ⟨w⟩
    | some p => exact (G.wateringTargetOn_some_iff _ p).mpr (G.watering_negative_loop e hloop hneg p)
  exact bad.bad (hA'.symm ▸ hwrote)

private theorem theta_exists_degree_three (hTheta : G.UnbalancedThetaOn A) :
    ∃ x, G.subgraphDegree A x = 3 := by
  obtain ⟨C,X,hC,hCirc,_,u,v,p,hu,_,hn,_,_,hpe,_⟩ := hTheta
  cases p with
  | nil => exact (hn rfl).elim
  | @cons e b v w =>
    have he := hpe e List.mem_cons_self
    have hD := hCirc.degree (G.vertex e b) hu
    have hSub : insert e C ⊆ A := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hh
      · exact he.1
      · exact hC hh
    have hL := G.supportDegree_mono hSub (G.vertex e b)
    have hS := G.incidenceDegree_pos_of_end e b
    have hmax := bad.shrubbery.subcubic (G.vertex e b)
    rw [← G.supportDegree_eq_subgraphDegree] at hD hmax
    unfold supportDegree at hL
    rw [Finset.sum_insert he.2] at hL
    exact ⟨G.vertex e b, by rw [← G.supportDegree_eq_subgraphDegree]; unfold supportDegree at *; omega⟩

/-- A minimal bad target has a degree-three vertex, the first conclusion
of the manuscript's Claim 1. -/
theorem exists_degree_three : ∃ v, G.subgraphDegree A v = 3 := by
  classical
  have hLoop : ¬ G.NegativeLoopOn A := by
    rintro ⟨e,he,hl,_⟩
    exact bad.loopless he hl
  cases t with
  | some p =>
    exact bad.theta_exists_degree_three (bad.hasTheta_of_some_of_no_negativeLoop hLoop)
  | none =>
    by_contra hD
    have hdeg (v : V) : G.subgraphDegree A v ≤ 2 :=
      Nat.le_of_lt_succ (lt_of_le_of_ne (bad.shrubbery.subcubic v) (fun h => hD ⟨v,h⟩))
    by_cases hF : G.ForestOn A
    · obtain ⟨w,_⟩ := G.watering_zero_binary_of_forest hF (fun v => by
        rw [G.supportDegree_eq_subgraphDegree]; exact bad.shrubbery.subcubic v)
      exact bad.bad ((G.wateringTargetOn_none_iff _).mpr ⟨w⟩)
    · unfold ForestOn at hF
      push Not at hF
      obtain ⟨C,hC,X,hCirc⟩ := hF
      have hSub (e : E) (he : e ∈ A) (b : Bool) (hv : G.vertex e b ∈ X) : e ∈ C :=
        G.endpoint_mem_of_same_subgraphDegree hC he b (by
          have hL := G.subgraphDegree_mono hC (G.vertex e b)
          rw [hCirc.degree _ hv] at hL ⊢
          have hU := hdeg (G.vertex e b)
          omega)
      have hCut : G.borderSupport A X = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heA,hex⟩ := Finset.mem_filter.mp he
        by_cases h₀ : G.vertex e false ∈ X
        · have heC := hSub e heA false h₀
          have hh := (G.mem_edgesInside.mp (hCirc.inside heC)).2.2
          exact hex (propext ⟨fun _ => hh,fun _ => h₀⟩)
        · by_cases h₁ : G.vertex e true ∈ X
          · have heC := hSub e heA true h₁
            exact h₀ (G.mem_edgesInside.mp (hCirc.inside heC)).2.1
          · exact hex (propext ⟨fun h => (h₀ h).elim,fun h => (h₁ h).elim⟩)
      obtain ⟨v,hv⟩ := hCirc.nonempty
      have hDeg : G.supportDegree C v = 2 := by
        rw [G.supportDegree_eq_subgraphDegree]
        exact hCirc.degree v hv
      obtain ⟨e,he,_,_⟩ := G.exists_incident_of_supportDegree_pos (by rw [hDeg]; decide)
      have hEnds := (G.mem_edgesInside.mp (hCirc.inside he)).2
      have hi : (G.insideSupport A X).Nonempty := ⟨e,Finset.mem_filter.mpr ⟨hC he,hEnds⟩⟩
      have ho : G.outsideSupport A X = ∅ := by
        by_contra h
        exact bad.no_empty_cut_split hCut hi (Finset.nonempty_iff_ne_empty.mpr h)
      have hCA : C = A := by
        apply Finset.Subset.antisymm hC
        intro f hf
        by_cases h₀ : G.vertex f false ∈ X
        · exact hSub f hf false h₀
        · by_cases h₁ : G.vertex f true ∈ X
          · exact hSub f hf true h₁
          · have hO : f ∈ G.outsideSupport A X := Finset.mem_filter.mpr ⟨hf,h₀,h₁⟩
            rw [ho] at hO
            exact (Finset.notMem_empty _ hO).elim
      have hX : 2 ≤ X.card := by
        have h2 : ({G.vertex e false, G.vertex e true} : Finset V) ⊆ X := by
          intro x hx
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl|rfl
          · exact hEnds.1
          · exact hEnds.2
        have h := Finset.card_le_card h2
        simpa [bad.loopless (hC he)] using h
      obtain ⟨w,_⟩ := G.watering_on_circuit hCirc (Or.inr hX)
      exact bad.bad ((G.wateringTargetOn_none_iff _).mpr ⟨hCA ▸ w⟩)

end MinimalBadWatering

end Flow8.SignedGraph
