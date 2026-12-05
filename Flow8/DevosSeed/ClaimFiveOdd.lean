import Flow8.DevosSeed.ClaimFiveOutside
import Flow8.DevosSeed.ClaimFiveTrail

/-! Claim 5 of DeVos et al., Lemma 6.13. In the negative-parity case,
combine two disjoint links with circuit arcs to find a removable
unbalanced circuit whose outside is balanced. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem eq_or_eq_of_add_eq_one (a b q : ZMod 2) (h : a + b = 1) :
    a = q ∨ b = q := by
  by_cases ha : a = q
  · exact Or.inl ha
  by_cases hb : b = q
  · exact Or.inr hb
  have he : a - q = b - q :=
    (two_eq_one_of_ne_zero _ (sub_ne_zero.mpr ha)).trans
      (two_eq_one_of_ne_zero _ (sub_ne_zero.mpr hb)).symm
  have he' : a = b := by
    have hh := congrArg (fun x : ZMod 2 => x + q) he
    simpa only [sub_add_cancel] using hh
  have hzero : (2 : ZMod 2) = 0 := by decide
  rw [he', ← two_mul, hzero, zero_mul] at h
  exact (zero_ne_one h).elim

/-- The two disjoint links and the arcs of the two unbalanced circuits
give an odd closed trail through all selected cubic vertices on the
left and through an endpoint of each link on the right. -/
theorem exists_oddCircuit_of_spanning_arc_and_links
    {A C D : Finset E} {X Y : Finset V} {x₁ x₂ y₁ y₂ : V}
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hCD : Disjoint C D)
    (a : G.CircuitArcPair C X x₁ x₂) (b : G.CircuitArcPair D Y y₁ y₂)
    (hDpar : G.negativeParityOn D = 1)
    (L₁ : G.CircuitLink A C D X Y x₁ y₁) (L₂ : G.CircuitLink A C D X Y x₂ y₂)
    (hX₁Y₁ : x₁ ≠ y₁)
    (hDis : ∀ v ∈ L₁.walk.vertices, v ∉ L₂.walk.vertices)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ T W, T ⊆ A ∧ G.CircuitOn T W ∧ G.negativeParityOn T = 1 ∧
      (∀ v ∈ a.tail.vertices, v ∈ W) ∧ y₁ ∈ W := by
  classical
  let P := a.tail.edges.toFinset
  let Q := L₁.walk.edges.toFinset
  let R := L₂.walk.edges.toFinset
  let k := G.negativeParityOn P + G.negativeParityOn Q + G.negativeParityOn R
  let q := 1 - k
  have hB := (G.negativeParityOn_union b.disjoint).symm
  rw [b.partition, hDpar] at hB
  have hChoice := eq_or_eq_of_add_eq_one _ _ q hB
  obtain ⟨d,hdN,hdD,hdPar⟩ :
      ∃ d : G.ActualWalk y₁ y₂, d.edges.Nodup ∧ d.edges.toFinset ⊆ D ∧
        G.negativeParityOn d.edges.toFinset = q := by
    rcases hChoice with h | h
    · exact ⟨b.head,b.head_edges,fun e he =>
        b.partition ▸ Finset.mem_union_left _ he,h⟩
    · refine ⟨b.tail.reversePath,?_,?_,?_⟩
      · simpa only [Remaining.Data.Walk.edges_reversePath,List.nodup_reverse] using b.tail_edges
      · rw [Remaining.Data.Walk.edges_reversePath,List.toFinset_reverse]
        exact fun e he => b.partition ▸ Finset.mem_union_right _ he
      · simpa only [Remaining.Data.Walk.edges_reversePath,List.toFinset_reverse] using h
  let S := d.edges.toFinset
  let w := ((a.tail.append L₁.walk).append d).append L₂.walk.reversePath
  have hPC : P ⊆ C := fun e he => a.partition ▸ Finset.mem_union_right _ he
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun e he hQ =>
    (L₁.edges_mem e (List.mem_toFinset.mp hQ)).2.1 (hPC he)
  have hPS : Disjoint P S := Finset.disjoint_left.mpr fun e he hS =>
    Finset.disjoint_left.mp hCD (hPC he) (hdD hS)
  have hPR : Disjoint P R := Finset.disjoint_left.mpr fun e he hR =>
    (L₂.edges_mem e (List.mem_toFinset.mp hR)).2.1 (hPC he)
  have hQS : Disjoint Q S := Finset.disjoint_left.mpr fun e he hS =>
    (L₁.edges_mem e (List.mem_toFinset.mp he)).2.2 (hdD hS)
  have hQR : Disjoint Q R := Finset.disjoint_left.mpr fun e hQ hR =>
    hDis (G.vertex e false) (L₁.walk.end_mem_vertices_of_edge (List.mem_toFinset.mp hQ) false)
      (L₂.walk.end_mem_vertices_of_edge (List.mem_toFinset.mp hR) false)
  have hSR : Disjoint S R := Finset.disjoint_left.mpr fun e hS hR =>
    (L₂.edges_mem e (List.mem_toFinset.mp hR)).2.2 (hdD hS)
  have hSep₂ : Disjoint (P ∪ Q) S := Finset.disjoint_union_left.mpr ⟨hPS,hQS⟩
  have hSep₃ : Disjoint ((P ∪ Q) ∪ S) R :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hPR,hQR⟩,hSR⟩
  have hAppend {l r : List E} (hl : l.Nodup) (hr : r.Nodup)
      (hSub : Disjoint l.toFinset r.toFinset) : (l ++ r).Nodup := by
    exact List.nodup_append'.mpr ⟨hl,hr,fun _ he hf =>
      Finset.disjoint_left.mp hSub (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hf)⟩
  have hTrail : w.edges.Nodup := by
    simp only [w, Remaining.Data.Walk.edges_append, Remaining.Data.Walk.edges_reversePath]
    have hs := hAppend (hAppend a.tail_edges L₁.edges_nodup hPQ) hdN
      (by simpa only [List.toFinset_append] using hSep₂)
    exact hAppend hs (by simpa only [List.nodup_reverse] using L₂.edges_nodup)
      (by simpa only [List.toFinset_append,List.toFinset_reverse] using hSep₃)
  have hWset : w.edges.toFinset = ((P ∪ Q) ∪ S) ∪ R := by
    simp only [w, Remaining.Data.Walk.edges_append, Remaining.Data.Walk.edges_reversePath,
      List.toFinset_append,List.toFinset_reverse,P,Q,R,S]
  have hWA : w.edges.toFinset ⊆ A := by
    rw [hWset]
    exact Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset (hPC.trans hCA) (fun e he => (L₁.edges_mem e (List.mem_toFinset.mp he)).1))
        (hdD.trans hDA))
      (fun e he => (L₂.edges_mem e (List.mem_toFinset.mp he)).1)
  have hNon : w.edges ≠ [] := by
    intro hn
    obtain ⟨e,he⟩ : Q.Nonempty := by
      have h := L₁.walk.edges_ne_nil_of_endpoints_ne hX₁Y₁
      change L₁.walk.edges.toFinset.Nonempty
      cases heq : L₁.walk.edges with
      | nil => exact (h heq).elim
      | cons e l => exact ⟨e,by simp⟩
    have ht : e ∈ w.edges.toFinset := hWset.symm ▸
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he))
    simp [hn] at ht
  have hCircuit := G.circuitOn_of_nonempty_closed_trail_subcubic w hNon hTrail
    (fun e he => hWA (List.mem_toFinset.mpr he)) hMax
  refine ⟨w.edges.toFinset,w.vertices.toFinset,hWA,hCircuit,?_,?_,?_⟩
  · rw [hWset,G.negativeParityOn_union hSep₃,G.negativeParityOn_union hSep₂,
      G.negativeParityOn_union hPQ, hdPar]
    exact (add_right_comm _ _ _).trans (add_sub_cancel k 1)
  · intro v hv
    apply List.mem_toFinset.mpr
    simp only [w, Remaining.Data.Walk.mem_vertices_append_iff]
    exact Or.inl (Or.inl (Or.inl hv))
  · apply List.mem_toFinset.mpr
    simp only [w, Remaining.Data.Walk.mem_vertices_append_iff]
    exact Or.inl (Or.inl (Or.inr L₁.walk.end_mem_vertices))

theorem MinimalBadWatering.claim_five_odd
    {A C D : Finset E} {X Y : Finset V}
    (h : G.MinimalBadWatering G.WateringWitnessOn A (some 1))
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCUn : ¬ G.BalancedOn C) (hDUn : ¬ G.BalancedOn D) (hXY : Disjoint X Y)
    (hCover : ∀ v, G.subgraphDegree A v = 3 → v ∈ X ∪ Y) : False := by
  have hRemC : G.RemovableCircuitOn A C X := ⟨hCA,hC,Or.inl hCUn⟩
  have hRemD : G.RemovableCircuitOn A D Y := ⟨hDA,hD,Or.inl hDUn⟩
  have hNoX : ¬ G.UnbalancedThetaOn (G.outsideSupport A X) := (h.removable_constraints hRemC).1
  have hNoY : ¬ G.UnbalancedThetaOn (G.outsideSupport A Y) := (h.removable_constraints hRemD).1
  obtain ⟨x₁,hx₁,z,hz,hxz,hx₁3,hz3⟩ := h.two_cubic_vertices_on_circuit_of_disjoint G
    hCA hDA hC hD hXY
  obtain ⟨x₂,a,hx₂,hxx,hx₂3,hArc⟩ :=
    hC.exists_arc_covering_cubic G hCUn hx₁ hz hxz hx₁3 hz3
  obtain ⟨y₁,hy₁,_,⟨L₁⟩⟩ := G.exists_circuitLink_from_cubic
    hCA hDA hC hD hCUn hNoY hXY hx₁ hx₁3 h.shrubbery.subcubic
    (fun _ => h.loopless) h.bridgelessOn
  obtain ⟨y₂,hy₂,_,⟨L₂⟩⟩ := G.exists_circuitLink_from_cubic
    hCA hDA hC hD hCUn hNoY hXY hx₂ hx₂3 h.shrubbery.subcubic
    (fun _ => h.loopless) h.bridgelessOn
  have hxy : x₁ ≠ y₁ := fun he => Finset.disjoint_left.mp hXY hx₁ (he.symm ▸ hy₁)
  have hDLink := L₁.disjoint_vertices_of_distinct G L₂ hCA hDA hC hD hx₁ hy₁ hx₂
    hxy hxx h.shrubbery.subcubic hCover
  have hyy : y₁ ≠ y₂ := fun he =>
    hDLink y₁ L₁.walk.end_mem_vertices (he.symm ▸ L₂.walk.end_mem_vertices)
  obtain ⟨b⟩ := hD.exists_arc_pair G hDUn hy₁ hy₂ hyy
  have hCD : Disjoint C D := Finset.disjoint_left.mpr (fun e he hd =>
    Finset.disjoint_left.mp hXY (G.mem_edgesInside.mp (hC.inside he)).2.1
      (G.mem_edgesInside.mp (hD.inside hd)).2.1)
  obtain ⟨T,W,hTA,hT,hTpar,hTCover,hWY⟩ := G.exists_oddCircuit_of_spanning_arc_and_links
    hCA hDA hCD a b (hD.negativeParity_one_of_unbalanced G hDUn) L₁ L₂ hxy hDLink
    h.shrubbery.subcubic
  have hTUn : ¬ G.BalancedOn T := fun hn =>
    one_ne_zero (hTpar.symm.trans (G.negativeParityOn_zero_of_balancedOn T hn (hT.even_degrees G)))
  have hOut := h.balanced_outside_of_claim_five_cover G hCA hDA hC hD hDUn hXY hNoX hCover
    (fun v hv hd => hTCover v (hArc v hv hd)) ⟨y₁,hy₁,hWY⟩
  exact h.no_removable_of_balanced_outside hOut hTpar ⟨hTA,hT,Or.inl hTUn⟩

/-- Claim 5 in its full form. No two vertex-disjoint unbalanced circuits
of a minimal bad shrubbery cover every cubic vertex. -/
theorem MinimalBadWatering.claim_five
    {A C D : Finset E} {X Y : Finset V} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCUn : ¬ G.BalancedOn C) (hDUn : ¬ G.BalancedOn D) (hXY : Disjoint X Y)
    (hCover : ∀ v, G.subgraphDegree A v = 3 → v ∈ X ∪ Y) : False := by
  cases t with
  | none => exact h.no_removable_of_none ⟨hCA,hC,Or.inl hCUn⟩
  | some p =>
    by_cases hp : p = 0
    · subst p
      exact h.claim_five_even G h.connected_active (active_inside (G := G) (A := A))
        hCA hDA hC hD hCUn hDUn hXY hCover
    · have hp' := two_eq_one_of_ne_zero _ hp
      subst p
      exact h.claim_five_odd G hCA hDA hC hD hCUn hDUn hXY hCover

end Flow8.SignedGraph
