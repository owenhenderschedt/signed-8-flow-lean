import Flow8.DevosSeed.WateringClaimOneDegrees
import Flow8.DevosSeed.TwoConnected

/-! A same-sign parallel pair violates the shrubbery density axiom at its
two vertices. Therefore a loopless minimal bad target with a degree-three
vertex has at least three active vertices. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

theorem ShrubberyOn.no_same_sign_parallel {A : Finset E} (hSh : G.ShrubberyOn A)
    {e f : E} (he : e ∈ A) (hf : f ∈ A) (hef : e ≠ f)
    (hloop : G.vertex e false ≠ G.vertex e true)
    (hend : G.unorderedEnds e = G.unorderedEnds f)
    (hneg : G.negative e ↔ G.negative f) : False := by
  classical
  let x := G.vertex e false
  let y := G.vertex e true
  let X : Finset V := {x,y}
  let B : Finset E := {e,f}
  let s (v : V) : ℤ := if v = y ∧ G.negative e then -1 else 1
  have hs (v : V) : s v = 1 ∨ s v = -1 := by
    unfold s
    split <;> simp
  have hXY : x ≠ y := hloop
  have hYX : y ≠ x := hXY.symm
  have hX2 : X.card = 2 := by simp [X,hXY]
  have hB2 : B.card = 2 := by simp [B,hef]
  have heB : e ∈ B := by simp [B]
  have hend' : (G.vertex f false = x ∧ G.vertex f true = y) ∨
      (G.vertex f false = y ∧ G.vertex f true = x) := by
    exact Sym2.eq_iff.mp hend.symm
  have hAll (d : E) (hd : d ∈ B) :
      (G.vertex d false = x ∧ G.vertex d true = y) ∨
      (G.vertex d false = y ∧ G.vertex d true = x) := by
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact hend'
  have hBA (d : E) (hd : d ∈ B) : d ∈ A := by
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl <;> assumption
  have hIn : B ⊆ G.edgesInside A X := by
    intro d hd
    rcases hAll d hd with h|h <;> exact
      G.mem_edgesInside.mpr ⟨hBA d hd,by simp [X,h.1],by simp [X,h.2]⟩
  have hComp (d : E) (hd : d ∈ B) : G.compatible s d := by
    have hN : G.negative d ↔ G.negative e := by
      simp only [B,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact Iff.rfl
      · exact hneg.symm
    have hh := hAll d hd
    unfold compatible
    by_cases hn : G.negative e
    · have hD := hN.mpr hn
      have hsgn : G.sign d false = G.sign d true := by unfold sign; rw [hD]
      rcases hh with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> rw [h0,h1,hsgn] <;>
        simp [s,hXY,hn]
    · have hD : ¬ G.negative d := fun h => hn (hN.mp h)
      have hsgn : G.sign d false + G.sign d true = 0 := by
        unfold negative at hD
        cases h0 : G.outward d false <;> cases h1 : G.outward d true <;>
          simp [sign,h0,h1] at hD ⊢
      simp [s,hn,hsgn]
  have hConn : G.ConnectedOn B X := by
    have hx : x ∈ X := by simp [X]
    have hy : y ∈ X := by simp [X]
    letI : Nonempty (↑X : Set V) := ⟨⟨x,hx⟩⟩
    refine ⟨?_⟩
    let H := (G.underlyingOn (↑B : Set E)).induce (↑X : Set V)
    have hxy : H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := ⟨hloop,e,heB,false,rfl,rfl⟩
    intro u v
    have hu : u.val = x ∨ u.val = y := by simpa [X] using u.property
    have hv : v.val = x ∨ v.val = y := by simpa [X] using v.property
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · rw [Subtype.ext (hu.trans hv.symm)]
    · change H.Reachable u v
      rw [show u = ⟨x,hx⟩ from Subtype.ext hu, show v = ⟨y,hy⟩ from Subtype.ext hv]
      exact hxy.reachable
    · change H.Reachable u v
      rw [show u = ⟨y,hy⟩ from Subtype.ext hu, show v = ⟨x,hx⟩ from Subtype.ext hv]
      exact hxy.symm.reachable
    · rw [Subtype.ext (hu.trans hv.symm)]
  have hDen := hSh.density B X s hIn hConn (by omega) hs hComp
  have hCompInside : B ⊆ G.compatibleInside A X s := fun d hd =>
    Finset.mem_filter.mpr ⟨hIn hd, hComp d hd⟩
  have hL := Finset.card_le_card hCompInside
  omega

namespace MinimalBadWatering

variable {G} [Fintype V] {A : Finset E} {t : Option (ZMod 2)}

theorem three_le_active_card (bad : G.MinimalBadWatering G.WateringWitnessOn A t) :
    3 ≤ (G.wateringVertices A).card := by
  classical
  obtain ⟨v,hv⟩ := bad.exists_degree_three
  have hD : G.supportDegree A v = 3 := by simpa [G.supportDegree_eq_subgraphDegree] using hv
  obtain ⟨e,he,_,_⟩ := G.exists_incident_of_supportDegree_pos (by rw [hD]; decide)
  let x := G.vertex e false
  let y := G.vertex e true
  let X := G.wateringVertices A
  let P : Finset V := {x,y}
  have hx : x ∈ X := G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end he false)
  have hy : y ∈ X := G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end he true)
  have hXY : x ≠ y := bad.loopless he
  have hP : P ⊆ X := by
    intro w hw
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hw
    exact hw.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
  have hP2 : P.card = 2 := by simp [P,hXY]
  by_contra h
  change ¬ 3 ≤ X.card at h
  have hEq : P = X := Finset.eq_of_subset_of_card_le hP (by omega)
  have hPar (f : E) (hf : f ∈ A) : G.unorderedEnds f = G.unorderedEnds e := by
    have h0 : G.vertex f false ∈ P := hEq.symm ▸
      G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end hf false)
    have h1 : G.vertex f true ∈ P := hEq.symm ▸
      G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end hf true)
    have hn := bad.loopless hf
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at h0 h1
    apply Sym2.eq_iff.mpr
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1
    · exact (hn (h0.trans h1.symm)).elim
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h0,h1⟩
    · exact (hn (h0.trans h1.symm)).elim
  have hCard : A.card ≤ 2 := by
    have hc : A.card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun d => decide (G.negative d))
      · intro d hd
        exact Finset.mem_univ _
      · intro d hd f hf eq
        by_contra hn
        exact bad.shrubbery.no_same_sign_parallel G hd hf hn (bad.loopless hd)
          ((hPar d hd).trans (hPar f hf).symm) (by simpa [decide_eq_decide] using eq)
    simpa using hc
  have hNV : G.supportDegree A v ≤ A.card := by
    unfold supportDegree
    calc
      _ ≤ ∑ d ∈ A, 1 := by
        apply Finset.sum_le_sum
        intro d hd
        have hn := bad.loopless hd
        unfold incidenceDegree
        by_cases h0 : G.vertex d false = v <;> by_cases h1 : G.vertex d true = v
        · exact (hn (h0.trans h1.symm)).elim
        · simp [h0,h1]
        · simp [h0,h1]
        · simp [h0,h1]
      _ = _ := by simp
  omega

theorem active_inside :
    A ⊆ G.edgesInside A (G.wateringVertices A) := by
  intro e he
  exact G.mem_edgesInside.mpr ⟨he,
    G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end he false),
    G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end he true)⟩

theorem active_min_degree_two (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    {v : V} (hv : v ∈ G.wateringVertices A) : 2 ≤ G.subgraphDegree A v := by
  classical
  have hZ : G.insideSupport A ({v} : Finset V) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have heq := (Finset.mem_filter.mp he).2
    have h0 : G.vertex e false = v := Finset.mem_singleton.mp heq.1
    have h1 : G.vertex e true = v := Finset.mem_singleton.mp heq.2
    exact bad.loopless (G.insideSupport_subset _ _ he) (h0.trans h1.symm)
  have hD := G.supportDegree_eq_singleton_shores A v
  have hPos := G.mem_wateringVertices.mp hv
  have hNo := bad.no_single_cut ({v} : Finset V)
  have hCard : G.supportDegree A v = (G.borderSupport A ({v} : Finset V)).card := by
    simpa [hZ] using hD
  rw [← G.supportDegree_eq_subgraphDegree]
  omega

theorem active_twoConnected (bad : G.MinimalBadWatering G.WateringWitnessOn A t) :
    Flow8.DevosSeed.Linkage.TwoConnected
      ((G.underlyingOn (↑A : Set E)).induce (↑(G.wateringVertices A) : Set V)) := by
  exact G.twoConnected_of_bridgelessOn (active_inside (G := G) (A := A))
    bad.connected_active bad.three_le_active_card bad.shrubbery.subcubic bad.bridgelessOn

end MinimalBadWatering
end Flow8.SignedGraph
