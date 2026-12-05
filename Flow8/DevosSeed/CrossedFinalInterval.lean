import Flow8.DevosSeed.ClaimTenSplice
import Flow8.DevosSeed.StructureInterval

/-! The second and last case of the crossed-core argument. The finite
ordered-boundary data are separated from the linkage theorem producing
them. The shore is the saturation of the interval between the extreme
attachments, not just the perimeter segment itself. -/

namespace Flow8.SignedGraph.CrossedCore

open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (K : G.CrossedCore A)

abbrev attachmentClass (v : V) : K.attachmentGraph.ConnectedComponent :=
  K.attachmentGraph.connectedComponentMk v

/-- The original perimeter in cyclic order, started at the fourth
corner. The marked sector from corner four to corner two contains
exactly the potentially relevant two open arcs and the first corner. -/
structure OrderedAttachments where
  length : ℕ
  vertexAt : Fin length → V
  edgeAt : Fin length → E
  vertex_inj : Function.Injective vertexAt
  vertex_exact : ∀ v, v ∈ K.perimeterVertices ↔ ∃ i, vertexAt i = v
  edge_exact : ∀ e, e ∈ K.perimeterEdges ↔ ∃ i, edgeAt i = e
  step : ∀ i, ∃ b : Bool, G.vertex (edgeAt i) b = vertexAt i ∧
    G.vertex (edgeAt i) (!b) = vertexAt (next i)
  sectorEnd : Fin length
  sector_contains : ∀ i, K.ArcInterior 0 (vertexAt i) ∨ K.ArcInterior 3 (vertexAt i) →
    0 < i.val ∧ i < sectorEnd
  sector_excludes : ∀ i, 0 < i.val → i < sectorEnd →
    vertexAt i ≠ K.corner 1 ∧ vertexAt i ≠ K.corner 2 ∧ vertexAt i ≠ K.corner 3
  nonInterlacing : NonInterlacing (K.attachmentClass ∘ vertexAt)

namespace OrderedAttachments

variable {K} (O : K.OrderedAttachments)

private theorem edge_selected (i : Fin O.length) : O.edgeAt i ∈ A :=
  K.perimeter_subset ((O.edge_exact _).mpr ⟨i,rfl⟩)

noncomputable abbrev saturatedInterval (a b : Fin O.length) : Finset V :=
  intervalShore O.vertexAt K.attachmentClass a b

private theorem saturatedInterval_connected {a b : Fin O.length} (hAB : a ≤ b) :
    G.ConnectedOn A (O.saturatedInterval a b) := by
  classical
  let S := O.saturatedInterval a b
  let H := (G.underlyingOn (↑A : Set E)).induce (↑S : Set V)
  let mk (i : Fin O.length) (hi : InArc a b i) : ↥(↑S : Set V) :=
    ⟨O.vertexAt i, (mem_intervalShore O.vertexAt K.attachmentClass a b _).mpr ⟨i,hi,rfl⟩⟩
  let r := mk a ⟨le_rfl,hAB⟩
  have hReach (k : Nat) : ∀ (hk : k < O.length) (ha : a.val ≤ k) (hb : k ≤ b.val),
      H.Reachable r (mk ⟨k,hk⟩ ⟨ha,hb⟩) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk ha hb
      by_cases he : k = a.val
      · have hEq : (⟨k,hk⟩ : Fin O.length) = a := Fin.ext he
        have hR : mk ⟨k,hk⟩ ⟨ha,hb⟩ = r := Subtype.ext (congrArg O.vertexAt hEq)
        rw [hR]
      · let j : Fin O.length := ⟨k-1, by omega⟩
        let i : Fin O.length := ⟨k,hk⟩
        have hstep : next j = i := by
          apply Fin.ext
          change (if k - 1 + 1 = O.length then 0 else k - 1 + 1) = k
          rw [show k-1+1=k by omega,if_neg (Nat.ne_of_lt hk)]
        have hne : O.vertexAt j ≠ O.vertexAt i := by
          intro heq
          have hv := congrArg Fin.val (O.vertex_inj heq)
          change k-1=k at hv
          omega
        have hj : InArc a b j := by
          change a.val ≤ k-1 ∧ k-1 ≤ b.val
          omega
        have hp : H.Reachable r (mk j hj) := ih (k-1) (by omega) j.isLt hj.1 hj.2
        obtain ⟨d,h₀,h₁⟩ := O.step j
        rw [hstep] at h₁
        exact hp.trans (SimpleGraph.Adj.reachable ⟨hne,O.edgeAt j,O.edge_selected j,d,h₀,h₁⟩)
  have hAll (v : ↥(↑S : Set V)) : H.Reachable r v := by
    obtain ⟨i,hi,hv⟩ := (mem_intervalShore O.vertexAt K.attachmentClass a b v.val).mp v.property
    have hr := hReach i.val i.isLt hi.1 hi.2
    have hvR : K.attachmentGraph.Reachable (O.vertexAt i) v.val :=
      SimpleGraph.ConnectedComponent.exact hv
    obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable K.attachmentEdges hvR
    have hps (w : V) (hw : w ∈ p.vertices) : w ∈ S := by
      apply (mem_intervalShore O.vertexAt K.attachmentClass a b w).mpr
      exact ⟨i,hi,SimpleGraph.ConnectedComponent.sound (G.actual_walk_reachable_of_mem p hp hw)⟩
    have hpReach := G.actual_walk_reachable_inside p A S (fun e he => K.attachment_subset (hp e he))
      hps v.val p.end_mem_vertices
    exact hr.trans hpReach
  exact { preconnected := fun u v => (hAll u).symm.trans (hAll v), nonempty := ⟨r⟩ }

private theorem saturatedInterval_boundary_subset
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0)) {a b : Fin O.length} (hAB : a ≤ b)
    (hLabel : K.attachmentClass (O.vertexAt a) = K.attachmentClass (O.vertexAt b))
    (hExt : ∀ i, K.attachmentClass (O.vertexAt i) = K.attachmentClass (O.vertexAt a) → InArc a b i)
    (hNo : ∀ i, InArc a b i → O.vertexAt i ≠ K.corner 1 ∧ O.vertexAt i ≠ K.corner 3) :
    G.boundaryOn A (O.saturatedInterval a b) ⊆ {O.edgeAt (prev a),O.edgeAt b} ∪ {K.close} := by
  classical
  let S := O.saturatedInterval a b
  have hClass (i : Fin O.length) : O.vertexAt i ∈ S ↔ InArc a b i :=
    (mem_intervalShore O.vertexAt K.attachmentClass a b _).trans
      (hit_iff_inArc (K.attachmentClass ∘ O.vertexAt) hLabel hExt O.nonInterlacing)
  have hNoCorner (j : Fin 4) (hj : j = 1 ∨ j = 3) :
      K.corner j ∉ S := by
    intro h
    obtain ⟨i,hi,hiL⟩ :=
      (mem_intervalShore O.vertexAt K.attachmentClass a b (K.corner j)).mp h
    have hr := SimpleGraph.ConnectedComponent.exact hiL
    have h' : O.vertexAt i = K.corner j := by
      -- Isolation is proved separately, so the corner label has no other representative.
      apply K.attachment_reach_corner_eq bad hr
    rcases hj with rfl|rfl
    · exact (hNo i hi).1 h'
    · exact (hNo i hi).2 h'
  have hNoY : K.interior ∉ S := by
    intro h
    obtain ⟨i,_,hi⟩ := (mem_intervalShore O.vertexAt K.attachmentClass a b K.interior).mp h
    have h' := K.attachment_reach_interior_eq (SimpleGraph.ConnectedComponent.exact hi)
    exact K.interior_outside ((O.vertex_exact _).mpr ⟨i,h'⟩)
  intro e he
  obtain ⟨heA,he'⟩ := G.mem_boundaryOn.mp he
  by_cases hC : e ∈ K.perimeterEdges
  · obtain ⟨i,rfl⟩ := (O.edge_exact _).mp hC
    obtain ⟨d,h₀,h₁⟩ := O.step i
    have hX : (O.vertexAt i ∈ S) ≠ (O.vertexAt (next i) ∈ S) := by
      cases d
      · change G.vertex (O.edgeAt i) true = O.vertexAt (next i) at h₁
        simpa only [h₀,h₁] using he'
      · change G.vertex (O.edgeAt i) false = O.vertexAt (next i) at h₁
        simpa only [h₀,h₁] using he'.symm
    have hIn : InArc a b i ≠ InArc a b (next i) := fun h =>
      hX (propext ((hClass i).trans ((Iff.of_eq h).trans (hClass _).symm)))
    rcases crossing_step hAB hIn with rfl|rfl <;> simp
  by_cases hcl : e = K.close
  · simp [hcl]
  by_cases hdiag : e ∈ K.diagonalEdges
  · have hNoD (d : Bool) : G.vertex e d ∉ S := by
      rcases K.diagonal_case hdiag d with h|h|h
      · exact h.symm ▸ hNoCorner 3 (.inr rfl)
      · exact h.symm ▸ hNoY
      · exact h.symm ▸ hNoCorner 1 (.inl rfl)
    exact (he' (propext ⟨fun h => (hNoD false h).elim,fun h => (hNoD true h).elim⟩)).elim
  have hAt : e ∈ K.attachmentEdges := by
    simp [attachmentEdges,heA,hC,hcl,hdiag]
  have hl : K.attachmentClass (G.vertex e false) = K.attachmentClass (G.vertex e true) := by
    by_cases hl : G.vertex e false = G.vertex e true
    · rw [hl]
    have hAdj : K.attachmentGraph.Adj (G.vertex e false) (G.vertex e true) :=
      ⟨hl,e,hAt,false,rfl,rfl⟩
    exact SimpleGraph.ConnectedComponent.sound hAdj.reachable
  exfalso
  apply he'
  apply propext
  rw [mem_intervalShore, mem_intervalShore,hl]


end OrderedAttachments

private theorem no_positive_small_cubic_shore
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (S : Finset V) (hCard : 2 ≤ S.card) (hConn : G.ConnectedOn A S)
    (hBound : (G.boundaryOn A S).card ≤ 3)
    (hDeg : ∀ v ∈ S, G.subgraphDegree A v = 3)
    (hPos : ∀ e ∈ G.edgesInside A S, ¬ G.negative e) : False := by
  classical
  let B := G.edgesInside A S
  let ψ : ((G.underlyingOn (↑A : Set E)).induce (↑S : Set V)) →g
      ((G.underlyingOn (↑B : Set E)).induce (↑S : Set V)) :=
    { toFun := id
      map_rel' := by
        intro u v h
        obtain ⟨hne,e,he,b,h₀,h₁⟩ := h
        change G.vertex e b = u.val at h₀
        change G.vertex e (!b) = v.val at h₁
        refine ⟨hne,e,G.mem_edgesInside.mpr ⟨he,?_⟩,b,h₀,h₁⟩
        cases b
        · exact ⟨h₀.symm ▸ u.property,h₁.symm ▸ v.property⟩
        · exact ⟨h₁.symm ▸ v.property,h₀.symm ▸ u.property⟩ }
  have hC : G.ConnectedOn B S := hConn.map ψ Function.surjective_id
  let s : V → ℤ := fun _ => 1
  have hSign (v : V) : s v = 1 ∨ s v = -1 := Or.inl rfl
  have hPos' (e : E) (he : e ∈ B) : G.compatible s e := by
    have hn := hPos e he
    unfold negative at hn
    cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
      simp [s,compatible,sign,h0,h1] at hn ⊢
  have hEq : G.compatibleInside A S s = B := by
    ext e
    exact ⟨fun he => (Finset.mem_filter.mp he).1,fun he => Finset.mem_filter.mpr ⟨he,hPos' e he⟩⟩
  have hDb := bad.shrubbery.density B S s (Finset.Subset.refl B) hC hCard hSign hPos'
  rw [hEq] at hDb
  have hSum := G.sum_subgraphDegree_eq_inside_boundary A S
  have hS : ∑ v ∈ S, G.subgraphDegree A v = 3 * S.card := by
    calc
      _ = ∑ _v ∈ S, 3 := Finset.sum_congr rfl hDeg
      _ = _ := by simp [Nat.mul_comm]
  rw [hS] at hSum
  change 3 * S.card = 2 * B.card + (G.boundaryOn A S).card at hSum
  omega

private theorem active_of_attachment_reachable {u v : V}
    (hu : u ∈ G.wateringVertices A) (h : K.attachmentGraph.Reachable u v) :
    v ∈ G.wateringVertices A := by
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => exact hu
  | cons ha _ =>
    obtain ⟨_,e,he,b,h₀,h₁⟩ := ha
    exact G.mem_wateringVertices.mpr (h₀ ▸ G.supportDegree_pos_of_end (K.attachment_subset he) b)

/-- The final interval obstruction. Once the perimeter has the ordered
attachment certificate, a minimal bad crossed core is impossible. -/
theorem OrderedAttachments.contradiction (O : K.OrderedAttachments)
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hPer : ∀ v ∈ K.perimeterVertices, G.subgraphDegree A v = 3) : False := by
  classical
  obtain ⟨e,c,s,he,hpos,h₀,h₁,hs⟩ := K.exists_first_arc_interior bad
  obtain ⟨t,ht,htne,htR⟩ := K.exists_second_attachment bad hs
    (hPer s (K.arcInterior_on_perimeter hs))
  obtain ⟨i,hi⟩ := (O.vertex_exact s).mp (K.arcInterior_on_perimeter hs)
  obtain ⟨j,hj⟩ := (O.vertex_exact t).mp ht
  let D := Finset.univ.filter (fun k : Fin O.length =>
    K.attachmentClass (O.vertexAt k) = K.attachmentClass s)
  have hD (k : Fin O.length) : k ∈ D ↔
      K.attachmentClass (O.vertexAt k) = K.attachmentClass s := by simp [D]
  have hiD : i ∈ D := (hD i).mpr (by rw [hi])
  have hjD : j ∈ D := (hD j).mpr (hj.symm ▸ SimpleGraph.ConnectedComponent.sound htR.symm)
  have hDnon : D.Nonempty := ⟨i,hiD⟩
  let a := D.min' hDnon
  let b := D.max' hDnon
  have haD : a ∈ D := D.min'_mem hDnon
  have hbD : b ∈ D := D.max'_mem hDnon
  have hExt' {k : Fin O.length} (hk : k ∈ D) : InArc a b k :=
    ⟨D.min'_le _ hk, D.le_max' _ hk⟩
  have hAB : a < b := by
    have hAB := (hExt' haD).2
    apply lt_of_le_of_ne hAB
    intro h
    have hiR := hExt' hiD
    have hjR := hExt' hjD
    have hiA : i = a := le_antisymm (hiR.2.trans h.symm.le) hiR.1
    have hjA : j = a := le_antisymm (hjR.2.trans h.symm.le) hjR.1
    have hij : i = j := hiA.trans hjA.symm
    exact htne (hj.symm.trans ((congrArg O.vertexAt hij).symm.trans hi))
  have hLabel : K.attachmentClass (O.vertexAt a) = K.attachmentClass (O.vertexAt b) :=
    ((hD a).mp haD).trans ((hD b).mp hbD).symm
  have hExt (k : Fin O.length)
      (hk : K.attachmentClass (O.vertexAt k) = K.attachmentClass (O.vertexAt a)) :
      InArc a b k := hExt' ((hD k).mpr (hk.trans ((hD a).mp haD)))
  have hSector {k : Fin O.length} (hk : k ∈ D) : 0 < k.val ∧ k < O.sectorEnd := by
    have hr : K.attachmentGraph.Reachable s (O.vertexAt k) :=
      SimpleGraph.ConnectedComponent.exact ((hD k).mp hk).symm
    apply O.sector_contains k
    exact K.attachment_reach_perimeter_arc03 bad e c s he hpos h₀ h₁ hs
      ((O.vertex_exact _).mpr ⟨k,rfl⟩) hr
  have hA := hSector haD
  have hB := hSector hbD
  have hNo (k : Fin O.length) (hk : InArc a b k) :
      O.vertexAt k ≠ K.corner 1 ∧ O.vertexAt k ≠ K.corner 2 ∧ O.vertexAt k ≠ K.corner 3 :=
    O.sector_excludes k (hA.1.trans_le hk.1) (lt_of_le_of_lt hk.2 hB.2)
  let S := O.saturatedInterval a b
  have hBoundSub := O.saturatedInterval_boundary_subset bad hAB.le hLabel hExt
    (fun k hk => ⟨(hNo k hk).1,(hNo k hk).2.2⟩)
  have hBound : (G.boundaryOn A S).card ≤ 3 := by
    calc
      _ ≤ ({O.edgeAt (prev a),O.edgeAt b} ∪ ({K.close} : Finset E)).card :=
        Finset.card_le_card hBoundSub
      _ ≤ ({O.edgeAt (prev a),O.edgeAt b} : Finset E).card + ({K.close} : Finset E).card :=
        Finset.card_union_le _ _
      _ ≤ 3 := by
        rw [Finset.card_singleton]
        exact Nat.add_le_add_right Finset.card_le_two 1
  have hNoCorner (r : Fin 4) (hr : r = 1 ∨ r = 2 ∨ r = 3) : K.corner r ∉ S := by
    intro h
    obtain ⟨k,hk,hL⟩ := (mem_intervalShore O.vertexAt K.attachmentClass a b (K.corner r)).mp h
    have heq := K.attachment_reach_corner_eq bad (SimpleGraph.ConnectedComponent.exact hL)
    rcases hr with rfl|rfl|rfl
    · exact (hNo k hk).1 heq
    · exact (hNo k hk).2.1 heq
    · exact (hNo k hk).2.2 heq
  have hNoY : K.interior ∉ S := by
    intro h
    obtain ⟨k,_,hL⟩ := (mem_intervalShore O.vertexAt K.attachmentClass a b K.interior).mp h
    have hEq := K.attachment_reach_interior_eq (SimpleGraph.ConnectedComponent.exact hL)
    exact K.interior_outside ((O.vertex_exact _).mpr ⟨k,hEq⟩)
  have hPos (f : E) (hf : f ∈ G.edgesInside A S) : ¬ G.negative f := by
    obtain ⟨hfA,hf₀,hf₁⟩ := G.mem_edgesInside.mp hf
    have hEnds (d : Bool) : G.vertex f d ∈ S := by cases d <;> assumption
    intro hn
    rcases (K.negatives f hfA).mp hn with rfl|rfl
    · exact hNoCorner 2 (.inr (.inl rfl)) (K.close_end ▸ hEnds (!K.close_bit))
    · have h0 := hEnds false
      rcases K.diagonal_case (List.mem_toFinset.mpr K.second_on_diagonal) false with h|h|h
      · exact hNoCorner 3 (.inr (.inr rfl)) (h ▸ h0)
      · exact hNoY (h ▸ h0)
      · exact hNoCorner 1 (.inl rfl) (h ▸ h0)
  have hDeg (v : V) (hv : v ∈ S) : G.subgraphDegree A v = 3 := by
    obtain ⟨k,hk,hL⟩ := (mem_intervalShore O.vertexAt K.attachmentClass a b v).mp hv
    have hActive := K.active_of_attachment_reachable
      (K.perimeter_mem_wateringVertices ((O.vertex_exact _).mpr ⟨k,rfl⟩))
      (SimpleGraph.ConnectedComponent.exact hL)
    have hLo := bad.active_min_degree_two hActive
    have hHi := bad.shrubbery.subcubic v
    by_contra hn
    have hD₂ : G.subgraphDegree A v = 2 := by omega
    exact hNoY ((K.degree_two_eq_interior bad hPer hD₂) ▸ hv)
  exact no_positive_small_cubic_shore bad S (intervalShore_card_ge_two O.vertexAt K.attachmentClass hAB O.vertex_inj)
    (O.saturatedInterval_connected hAB.le) hBound hDeg hPos

end Flow8.SignedGraph.CrossedCore
