import Flow8.DevosSeed.WateringOutside

/-! Removable circuit extension. This module first establishes the extension
from abstract ternary corrections and then specializes it to an unbalanced circuit. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

def chordSupport (A C : Finset E) (X : Finset V) : Finset E :=
  G.insideSupport A X \ C

/-- The removable circuit uses only internal edges and gives exactly two
incidences at each vertex of its shore. Loops count twice. -/
structure CircuitShore (A C : Finset E) (X : Finset V) : Prop where
  cycle_internal : C ⊆ G.insideSupport A X
  internal_degree : ∀ v ∈ X, G.supportDegree C v = 2

namespace CircuitShore

variable {G} {A C : Finset E} {X : Finset V} (J : G.CircuitShore A C X)
include J

theorem cycle_subset : C ⊆ A :=
  J.cycle_internal.trans (G.insideSupport_subset A X)

theorem cycle_end_mem {e : E} (he : e ∈ C) (b : Bool) : G.vertex e b ∈ X := by
  have h := (Finset.mem_filter.mp (J.cycle_internal he)).2
  cases b
  · exact h.1
  · exact h.2

theorem not_mem_outside {e : E} (he : e ∈ C) : e ∉ G.outsideSupport A X :=
  fun h => (Finset.mem_filter.mp h).2.1 (J.cycle_end_mem he false)

theorem not_mem_border {e : E} (he : e ∈ C) : e ∉ G.borderSupport A X :=
  fun h => (Finset.mem_filter.mp h).2
    (propext ⟨fun _ => J.cycle_end_mem he true, fun _ => J.cycle_end_mem he false⟩)

theorem degree_not_mem {v : V} (hv : v ∉ X) : G.supportDegree C v = 0 := by
  unfold supportDegree
  refine Finset.sum_eq_zero fun e he => ?_
  have hn (b : Bool) : G.vertex e b ≠ v := fun h => hv (h ▸ J.cycle_end_mem he b)
  simp [incidenceDegree, hn]

theorem degree_lower {v : V} (hv : v ∈ X) : 2 ≤ G.supportDegree A v := by
  rw [← J.internal_degree v hv]
  exact G.supportDegree_mono J.cycle_subset v

end CircuitShore

theorem outside_disjoint_border {A : Finset E} {X : Finset V} {e : E}
    (he : e ∈ G.outsideSupport A X) : e ∉ G.borderSupport A X := by
  have h := (Finset.mem_filter.mp he).2
  intro hb
  exact (Finset.mem_filter.mp hb).2 (propext ⟨fun h' => (h.1 h').elim, fun h' => (h.2 h').elim⟩)

theorem inside_not_mem_border {A : Finset E} {X : Finset V} {e : E}
    (he : e ∈ G.insideSupport A X) : e ∉ G.borderSupport A X := by
  have h := (Finset.mem_filter.mp he).2
  intro hb
  exact (Finset.mem_filter.mp hb).2 (propext ⟨fun _ => h.2, fun _ => h.1⟩)

theorem inside_not_mem_outside {A : Finset E} {X : Finset V} {e : E}
    (he : e ∈ G.insideSupport A X) : e ∉ G.outsideSupport A X := by
  intro ho
  exact (Finset.mem_filter.mp ho).2.1 (Finset.mem_filter.mp he).2.1

private theorem support_cases {A C : Finset E} {X : Finset V} {e : E} (he : e ∈ A) :
    e ∈ G.outsideSupport A X ∨ e ∈ G.borderSupport A X ∨ e ∈ G.chordSupport A C X ∨ e ∈ C := by
  by_cases hC : e ∈ C
  · exact Or.inr (Or.inr (Or.inr hC))
  by_cases h₀ : G.vertex e false ∈ X <;> by_cases h₁ : G.vertex e true ∈ X
  · exact Or.inr (Or.inr (Or.inl (by simp [chordSupport,insideSupport,he,h₀,h₁,hC])))
  · exact Or.inr (Or.inl (by simp [borderSupport,he,h₀,h₁]))
  · exact Or.inr (Or.inl (by simp [borderSupport,he,h₀,h₁]))
  · exact Or.inl (by simp [outsideSupport,he,h₀,h₁])

theorem netThree_add (f g : E → ZMod 3) (v : V) :
    G.netThree (fun e => f e + g e) v = G.netThree f v + G.netThree g v := by
  simpa using G.netThree_add_mul f g 1 v

theorem netThree_chords_zero_outside {A C : Finset E} {X : Finset V}
    (c : E → ZMod 3) (hc : ∀ e ∉ G.chordSupport A C X, c e = 0) {v : V} (hv : v ∉ X) :
    G.netThree c v = 0 := by
  apply G.netThree_zero_out_at _ _ hc v
  intro e he b hb
  have hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  cases b
  · exact hv (hb ▸ hi.1)
  · exact hv (hb ▸ hi.2)

theorem netThree_outside_zero_inside {A : Finset E} {X : Finset V}
    (w : G.WateringOn (G.outsideSupport A X)) {v : V} (hv : v ∈ X) :
    G.netThree w.three v = 0 := by
  apply G.netThree_zero_out_at _ _ (fun e he => (w.zero_out e he).2) v
  intro e he b hb
  have h := (Finset.mem_filter.mp he).2
  cases b
  · exact h.1 (hb.symm ▸ hv)
  · exact h.2 (hb.symm ▸ hv)

/-- Assemble the outside, border, chord and circuit maps. The cycle edges
acquire binary value one and no other new edge acquires a binary value. -/
theorem watering_extend_if_corrected
    {A C : Finset E} {X : Finset V} (J : G.CircuitShore A C X)
    (w : G.WateringOn (G.outsideSupport A X))
    (b c x : E → ZMod 3)
    (hb1 : ∀ e ∈ G.borderSupport A X, b e ≠ 0)
    (hb0 : ∀ e ∉ G.borderSupport A X, b e = 0)
    (hc1 : ∀ e ∈ G.chordSupport A C X, c e ≠ 0)
    (hc0 : ∀ e ∉ G.chordSupport A C X, c e = 0)
    (hx0 : ∀ e ∉ C, x e = 0)
    (hout : ∀ v ∉ X, wateringTernary (G.supportDegree A v)
      (G.netThree (fun e => w.three e + b e) v))
    (hin : ∀ v ∈ X, wateringTernary (G.supportDegree A v)
      (G.netThree (fun e => w.three e + b e + c e + x e) v)) :
    ∃ f : G.WateringOn A, (∀ e ∈ G.outsideSupport A X, f.two e = w.two e ∧ f.three e = w.three e) ∧
      f.binarySupport = w.binarySupport ∪ C := by
  classical
  let marker (e : E) : ZMod 2 := if e ∈ C then 1 else 0
  let bin (e : E) : ZMod 2 := w.two e + marker e
  let ter (e : E) : ZMod 3 := w.three e + b e + c e + x e
  have hz0 {e : E} (he : e ∈ G.outsideSupport A X) :
      b e = 0 ∧ c e = 0 ∧ x e = 0 ∧ marker e = 0 := by
    have hnotC : e ∉ C := fun h => J.not_mem_outside h he
    have hnotChord : e ∉ G.chordSupport A C X :=
      fun h => G.inside_not_mem_outside (Finset.mem_sdiff.mp h).1 he
    exact ⟨hb0 e (G.outside_disjoint_border he), hc0 e hnotChord, hx0 e hnotC, by simp [marker, hnotC]⟩
  have hz1 {e : E} (he : e ∈ G.borderSupport A X) :
      w.three e = 0 ∧ c e = 0 ∧ x e = 0 := by
    have hnotC : e ∉ C := fun h => J.not_mem_border h he
    have hnotChord : e ∉ G.chordSupport A C X :=
      fun h => G.inside_not_mem_border (Finset.mem_sdiff.mp h).1 he
    have hnotOutside : e ∉ G.outsideSupport A X := fun h => G.outside_disjoint_border h he
    exact ⟨(w.zero_out e hnotOutside).2, hc0 e hnotChord, hx0 e hnotC⟩
  have hz2 {e : E} (he : e ∈ G.chordSupport A C X) :
      w.three e = 0 ∧ b e = 0 ∧ x e = 0 := by
    obtain ⟨hin, hnotC⟩ := Finset.mem_sdiff.mp he
    exact ⟨(w.zero_out e (G.inside_not_mem_outside hin)).2,
      hb0 e (G.inside_not_mem_border hin), hx0 e hnotC⟩
  let f : G.WateringOn A := {
    two := bin, three := ter
    zero_out := by
      intro e he
      have h0 : e ∉ G.outsideSupport A X := fun h => he (G.outsideSupport_subset A X h)
      have h1 : e ∉ G.borderSupport A X := fun h => he (G.borderSupport_subset A X h)
      have h2 : e ∉ G.chordSupport A C X :=
        fun h => he (G.insideSupport_subset A X (Finset.mem_sdiff.mp h).1)
      have h3 : e ∉ C := fun h => he (J.cycle_subset h)
      simp [bin, marker, ter, h3, (w.zero_out e h0).1, (w.zero_out e h0).2,
        hb0 e h1, hc0 e h2, hx0 e h3]
    nonzero_in := by
      intro e he
      rcases G.support_cases (C := C) (X := X) he with h | h | h | h
      · obtain ⟨h0,h1,h2,h3⟩ := hz0 h
        simpa [bin,ter,h0,h1,h2,h3] using w.nonzero_in e h
      · obtain ⟨h0,h1,h2⟩ := hz1 h
        right
        simpa [ter,h0,h1,h2] using hb1 e h
      · obtain ⟨h0,h1,h2⟩ := hz2 h
        right
        simpa [ter,h0,h1,h2] using hc1 e h
      · left
        simp [bin, marker, h, (w.zero_out e (J.not_mem_outside h)).1]
    binary_conserved := by
      intro v
      unfold bin marker
      rw [G.netTwo_add, w.binary_conserved, G.netTwo_indicator]
      by_cases hv : v ∈ X
      · rw [J.internal_degree v hv]
        decide
      · simp [J.degree_not_mem hv]
    ternary_conserved := by
      intro v
      by_cases hv : v ∈ X
      · exact hin v hv
      · have hc := G.netThree_chords_zero_outside c hc0 hv
        have hx : G.netThree x v = 0 :=
          G.netThree_zero_out_at _ x hx0 v (fun e he d h => hv (h ▸ J.cycle_end_mem he d))
        unfold ter
        rw [G.netThree_add, G.netThree_add, hc, hx, add_zero, add_zero]
        exact hout v hv }
  refine ⟨f, fun e he => ?_, ?_⟩
  · obtain ⟨h0,h1,h2,h3⟩ := hz0 he
    simp [f,bin,ter,h0,h1,h2,h3]
  · ext e
    rw [f.mem_binarySupport, Finset.mem_union, w.mem_binarySupport]
    by_cases he : e ∈ C
    · simp [he,f,bin,marker,(w.zero_out e (J.not_mem_outside he)).1]
    · simp [he,f,bin,marker]

theorem watering_extend_unbalanced [Fintype V]
    {A C : Finset E} {X : Finset V} (J : G.CircuitShore A C X)
    (w : G.WateringOn (G.outsideSupport A X))
    (hmax : ∀ v, G.supportDegree A v ≤ 3)
    (hU : ∀ v ∈ X, (G.signedCover (↑C : Set E)).Reachable (v,true) (v,false)) :
    ∃ f : G.WateringOn A, (∀ e ∈ G.outsideSupport A X, f.two e = w.two e ∧ f.three e = w.three e) ∧
      f.binarySupport = w.binarySupport ∪ C := by
  classical
  obtain ⟨b,hb1,hb0,hout⟩ := G.exists_border_padding A X w hmax
  let c (e : E) : ZMod 3 := if e ∈ G.chordSupport A C X then 1 else 0
  let goal (v : V) : ZMod 3 := if G.supportDegree A v = 3 then 0 else 1
  let base (e : E) := w.three e + b e + c e
  let demand (v : V) := if v ∈ X then goal v - G.netThree base v else 0
  obtain ⟨x,hx0,hx⟩ := G.realizes_ternary_demand_of_unbalanced (↑C : Set E) demand (by
    intro v hn
    apply hU v
    by_contra hn'
    exact hn (by simp [demand, hn']))
  refine G.watering_extend_if_corrected J w b c x hb1 hb0
    (fun e he => by simp [c,he]) (fun e he => by simp [c,he]) hx0 hout ?_
  intro v hv
  have hnet : G.netThree (fun e => w.three e + b e + c e + x e) v = goal v := by
    change G.netThree (fun e => base e + x e) v = _
    rw [G.netThree_add, hx]
    simp [demand, hv]
  rw [hnet]
  have hd := J.degree_lower hv
  have h0 : G.supportDegree A v ≠ 0 := by omega
  by_cases h3 : G.supportDegree A v = 3 <;> simp [wateringTernary, goal, h3, h0]

end Flow8.SignedGraph
