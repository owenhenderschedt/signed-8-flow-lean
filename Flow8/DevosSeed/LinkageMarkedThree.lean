import Flow8.DevosSeed.LinkageJoinMarked
import Flow8.DevosSeed.LinkageEdgeCuts
import Flow8.DevosSeed.LinkageEvenCompletion

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Every edge in an even subcubic support belongs to a concrete circuit. -/
theorem exists_circuit_on_even_containing {A : Finset E} (hA : G.EvenOn A)
    {e : E} (he : e ∈ A) : ∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ e ∈ C := by
  have hr := G.bridgelessOn_of_evenOn hA e he
  obtain ⟨p,hpV,hpE,hp⟩ := G.exists_actual_path_of_reachable (A.erase e) hr
  have hne : e ∉ p.edges := fun h => Finset.notMem_erase e A (hp _ h)
  refine ⟨insert e p.edges.toFinset,?_,p.vertices.toFinset,
    G.circuitOn_insert_closing e p hpV hpE hne,Finset.mem_insert_self _ _⟩
  intro f hf
  exact (Finset.mem_insert.mp hf).elim (fun h => h.symm ▸ he)
    (fun h => Finset.mem_of_mem_erase (hp _ (List.mem_toFinset.mp h)))

/-- Deleting a circuit leaves an even support. -/
theorem EvenOn.sdiff_circuit {A C : Finset E} {X : Finset V}
    (hA : G.EvenOn A) (hC : G.CircuitOn C X) (hCA : C ⊆ A) : G.EvenOn (A \ C) := by
  intro v
  have hDis : Disjoint C (A \ C) := Finset.disjoint_sdiff
  have h := G.subgraphDegree_union hDis v
  rw [Finset.union_sdiff_of_subset hCA] at h
  rw [Nat.even_iff]
  have h₀ := Nat.even_iff.mp (hA v)
  have h₁ := Nat.even_iff.mp (hC.even_degrees G v)
  omega

/-- In a subcubic graph, two concrete circuits with disjoint edges also
have disjoint vertices. -/
theorem CircuitOn.vertex_disjoint_of_edge_disjoint
    {A C D : Finset E} {X Y : Finset V}
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hCD : Disjoint C D)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3) : Disjoint X Y := by
  apply Finset.disjoint_left.mpr
  intro v hvX hvY
  have h := (G.subgraphDegree_mono (Finset.union_subset hCA hDA) v).trans (hDeg v)
  rw [G.subgraphDegree_union hCD,hC.degree v hvX,hD.degree v hvY] at h
  omega

theorem CircuitOn.vertices_inside_support {A C : Finset E} {W X : Finset V}
    (hC : G.CircuitOn C X) (hCA : C ⊆ A)
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W) : X ⊆ W := by
  intro v hv
  obtain ⟨e,he,b,hb⟩ := hC.incident_at G hv
  exact hb ▸ hEnds e (hCA he) b

theorem CircuitOn.card_ge_two_of_loopless
    {A C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) (hCA : C ⊆ A)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) : 2 ≤ X.card := by
  obtain ⟨v,hv⟩ := hC.nonempty
  obtain ⟨e,he,_,_⟩ := hC.incident_at G hv
  have hEnds := (G.mem_edgesInside.mp (hC.inside he)).2
  have hTwo := Finset.one_lt_card.mpr ⟨_,hEnds.1,_,hEnds.2,hLoop e (hCA he)⟩
  omega

/-- A 3-edge-connected subcubic support has a single circuit through
any three distinct edges already present in an even support. -/
theorem exists_circuit_through_three_of_even_of_large_cuts {W : Finset V} {A D : Finset E}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    
    (hCut : ∀ X ⊆ W, 2 ≤ X.card → 2 ≤ (W \ X).card → 3 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (hDA : D ⊆ A) (hD : G.EvenOn D) {e f g : E}
    (he : e ∈ D) (hf : f ∈ D) (hg : g ∈ D)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    ∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ e ∈ C ∧ f ∈ C ∧ g ∈ C := by
  classical
  have join {C K : Finset E} {X Y : Finset V}
      (hCA : C ⊆ A) (hKA : K ⊆ A)
      (hC : G.CircuitOn C X) (hK : G.CircuitOn K Y)
      (hCK : Disjoint C K) {a b c : E}
      (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) (hc : c ∈ K) :
      ∃ B ⊆ A, ∃ Z, G.CircuitOn B Z ∧ a ∈ B ∧ b ∈ B ∧ c ∈ B := by
    have hXY := hC.vertex_disjoint_of_edge_disjoint G hK hCA hKA hCK hDeg
    obtain ⟨L⟩ := G.exists_three_edge_links_of_large_cuts hEnds hCut
      (hC.vertices_inside_support G hCA hEnds) (hK.vertices_inside_support G hKA hEnds)
      (hC.card_ge_two_of_loopless G hCA hLoop) (hK.card_ge_two_of_loopless G hKA hLoop) hXY
    obtain ⟨F⟩ := L.trim G
    exact F.join_two_and_one G hXY hC hK hCA hKA hLoop hDeg ha hb hab hc
  have pick {C : Finset E} {X : Finset V}
      (hCD : C ⊆ D) (hC : G.CircuitOn C X) {a : E} (ha : a ∈ D) (haC : a ∉ C) :
      ∃ K ⊆ D \ C, ∃ Y, G.CircuitOn K Y ∧ a ∈ K := by
    exact G.exists_circuit_on_even_containing (hD.sdiff_circuit G hC hCD)
      (Finset.mem_sdiff.mpr ⟨ha,haC⟩)
  have hdis {C K : Finset E} (h : K ⊆ D \ C) : Disjoint C K :=
    Finset.disjoint_left.mpr (fun _ hc hk => (Finset.mem_sdiff.mp (h hk)).2 hc)
  obtain ⟨C,hCD,X,hC,heC⟩ := G.exists_circuit_on_even_containing hD he
  have hCA := hCD.trans hDA
  by_cases hfC : f ∈ C
  · by_cases hgC : g ∈ C
    · exact ⟨C,hCA,X,hC,heC,hfC,hgC⟩
    · obtain ⟨K,hKD,Y,hK,hgK⟩ := pick hCD hC hg hgC
      exact join hCA (hKD.trans (Finset.sdiff_subset.trans hDA)) hC hK (hdis hKD)
        heC hfC hef hgK
  · by_cases hgC : g ∈ C
    · obtain ⟨K,hKD,Y,hK,hfK⟩ := pick hCD hC hf hfC
      obtain ⟨B,hB,Z,hZ,heB,hgB,hfB⟩ :=
        join hCA (hKD.trans (Finset.sdiff_subset.trans hDA)) hC hK (hdis hKD)
          heC hgC heg hfK
      exact ⟨B,hB,Z,hZ,heB,hfB,hgB⟩
    · obtain ⟨K,hKD,Y,hK,hfK⟩ := pick hCD hC hf hfC
      have hKA := hKD.trans (Finset.sdiff_subset.trans hDA)
      by_cases hgK : g ∈ K
      · obtain ⟨B,hB,Z,hZ,hfB,hgB,heB⟩ :=
          join hKA hCA hK hC (hdis hKD).symm hfK hgK hfg heC
        exact ⟨B,hB,Z,hZ,heB,hfB,hgB⟩
      · have hParity := (hD.sdiff_circuit G hC hCD).sdiff_circuit G hK hKD
        have hgRest : g ∈ (D \ C) \ K := Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hg,hgC⟩,hgK⟩
        obtain ⟨F,hFD,Z,hF,hgF⟩ := G.exists_circuit_on_even_containing hParity hgRest
        have hFDC := hFD.trans Finset.sdiff_subset
        have hFA := hFDC.trans (Finset.sdiff_subset.trans hDA)
        have hXZ := hC.vertex_disjoint_of_edge_disjoint G hF hCA hFA (hdis hFDC) hDeg
        have hXY := hC.vertex_disjoint_of_edge_disjoint G hK hCA hKA (hdis hKD) hDeg
        have hKF : Disjoint K F := Finset.disjoint_left.mpr
          (fun _ hK hF => (Finset.mem_sdiff.mp (hFD hF)).2 hK)
        have hYZ := hK.vertex_disjoint_of_edge_disjoint G hF hKA hFA hKF hDeg
        obtain ⟨L⟩ := G.exists_three_edge_links_of_large_cuts hEnds hCut
          (hC.vertices_inside_support G hCA hEnds)
          (Finset.union_subset (hK.vertices_inside_support G hKA hEnds)
            (hF.vertices_inside_support G hFA hEnds))
          (hC.card_ge_two_of_loopless G hCA hLoop)
          ((hK.card_ge_two_of_loopless G hKA hLoop).trans
            (Finset.card_le_card Finset.subset_union_left))
          (Finset.disjoint_union_right.mpr ⟨hXY,hXZ⟩)
        obtain ⟨L'⟩ := L.trim G
        obtain ⟨B,hB,U,hU,heB,hh⟩ := L'.join_one_and_one_of_two G hXY hXZ hYZ
          hC hK hF hCA hKA hFA hLoop hDeg heC hfK hgF
        rcases hh with ⟨hfB,hBF⟩ | ⟨hgB,hBK⟩
        · exact join hB hFA hU hF hBF heB hfB hef hgF
        · obtain ⟨P,hP,T,hT,heP,hgP,hfP⟩ := join hB hKA hU hK hBK heB hgB heg hfK
          exact ⟨P,hP,T,hT,heP,hfP,hgP⟩

/-- The three-edge form of the Watkins–Mesner obstruction in a subcubic
support whose proper nonempty cuts have at least three edges: either one
circuit contains all marks, or the three marks are the entire cut. -/
theorem circuit_through_three_or_marked_cut_of_large_cuts {W : Finset V} {A : Finset E}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊆ W, 2 ≤ X.card → 2 ≤ (W \ X).card → 3 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {e f g : E} (he : e ∈ A) (hf : f ∈ A) (hg : g ∈ A)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hMarkCut : ∀ X ⊂ W, X.Nonempty → G.boundaryOn A X ⊆ {e,f,g} →
      3 ≤ (G.boundaryOn A X).card) :
    (∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ e ∈ C ∧ f ∈ C ∧ g ∈ C) ∨
      ∃ X ⊂ W, X.Nonempty ∧ G.boundaryOn A X = {e,f,g} := by
  classical
  let L : Finset E := {e,f,g}
  have hLA : L ⊆ A := by intro d hd; simp [L] at hd; rcases hd with rfl | rfl | rfl <;> assumption
  let R := A \ L
  by_cases hR : ∀ d ∈ L, (G.underlyingOn (↑R : Set E)).Reachable (G.vertex d false) (G.vertex d true)
  · obtain ⟨D,hD,hParity,hL⟩ := G.evenOn_contains_of_alternates hLA hR
    exact Or.inl (G.exists_circuit_through_three_of_even_of_large_cuts hEnds hCut hLoop hDeg hD hParity
      (hL (by simp [L])) (hL (by simp [L])) (hL (by simp [L])) hef heg hfg)
  · push Not at hR
    obtain ⟨d,hd,hn⟩ := hR
    let X := G.reachableShore R (G.vertex d false) ∩ W
    have hX (v : V) : v ∈ X ↔ (G.underlyingOn (↑R : Set E)).Reachable (G.vertex d false) v ∧ v ∈ W := by
      simp [X]
    have hL : G.vertex d false ∈ X := (hX _).mpr ⟨.refl _,hEnds d (hLA hd) false⟩
    have hRight : G.vertex d true ∉ X := fun hm => hn ((hX _).mp hm).1
    have hProper : X ⊂ W := (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
      ⟨G.vertex d true,hEnds d (hLA hd) true,hRight⟩
    have hBelow : G.boundaryOn A X ⊆ L := by
      intro a ha
      by_contra hNot
      obtain ⟨haA,haCut⟩ := G.mem_boundaryOn.mp ha
      have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨haA,hNot⟩
      apply haCut
      apply propext
      have hh (b : Bool) (hm : G.vertex a b ∈ X) : G.vertex a (!b) ∈ X :=
        (hX _).mpr ⟨((hX _).mp hm).1.trans (G.reachable_step_of_mem R a haR b),
          hEnds a haA (!b)⟩
      exact ⟨hh false,hh true⟩
    have hCard := hMarkCut X hProper ⟨_,hL⟩ hBelow
    have hLC : L.card = 3 := by simp [L,hef,heg,hfg,Finset.card_insert_of_notMem]
    exact Or.inr ⟨X,hProper,⟨_,hL⟩,Finset.eq_of_subset_of_card_le hBelow (hLC ▸ hCard)⟩

/-- Version using 3-edge connectivity on every proper nonempty cut. -/
theorem circuit_through_three_or_marked_cut {W : Finset V} {A : Finset E}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 3 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {e f g : E} (he : e ∈ A) (hf : f ∈ A) (hg : g ∈ A)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    (∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ e ∈ C ∧ f ∈ C ∧ g ∈ C) ∨
      ∃ X ⊂ W, X.Nonempty ∧ G.boundaryOn A X = {e,f,g} := by
  refine G.circuit_through_three_or_marked_cut_of_large_cuts hEnds ?_ hLoop hDeg
    he hf hg hef heg hfg (fun X hX hn _ => hCut X hX hn)
  intro X hX hn hm
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (W \ X).card)
  exact hCut X ((Finset.ssubset_iff_of_subset hX).mpr
    ⟨x,(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩) (Finset.card_pos.mp (by omega))

end Flow8.SignedGraph
