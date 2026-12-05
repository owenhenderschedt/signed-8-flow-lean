import Flow8.DevosSeed.WateringGlue

/-! The bridge-gluing lemma with ordinary one-edge-cut hypotheses. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

theorem supportDegree_inside_zero_of_notMem (A : Finset E) (X : Finset V) {v : V}
    (hv : v ∉ X) : G.supportDegree (G.insideSupport A X) v = 0 := by
  unfold supportDegree
  refine Finset.sum_eq_zero fun e he => ?_
  have h := (Finset.mem_filter.mp he).2
  have h₀ : G.vertex e false ≠ v := fun heq => hv (heq ▸ h.1)
  have h₁ : G.vertex e true ≠ v := fun heq => hv (heq ▸ h.2)
  simp [incidenceDegree, h₀,h₁]

theorem supportDegree_outside_zero_of_mem (A : Finset E) (X : Finset V) {v : V}
    (hv : v ∈ X) : G.supportDegree (G.outsideSupport A X) v = 0 := by
  unfold supportDegree
  refine Finset.sum_eq_zero fun e he => ?_
  have h := (Finset.mem_filter.mp he).2
  have h₀ : G.vertex e false ≠ v := fun heq => h.1 (heq.symm ▸ hv)
  have h₁ : G.vertex e true ≠ v := fun heq => h.2 (heq.symm ▸ hv)
  simp [incidenceDegree,h₀,h₁]

theorem vertexSeparated_inside_outside (A : Finset E) (X : Finset V) :
    G.VertexSeparated (G.insideSupport A X) (G.outsideSupport A X) := by
  intro v
  by_cases hv : v ∈ X
  · exact Or.inr (G.supportDegree_outside_zero_of_mem A X hv)
  · exact Or.inl (G.supportDegree_inside_zero_of_notMem A X hv)

private theorem insert_inside_outside_of_boundary_single {A : Finset E} {X : Finset V} {e : E}
    (hcut : G.borderSupport A X = {e}) :
    insert e (G.insideSupport A X ∪ G.outsideSupport A X) = A := by
  classical
  have hem : e ∈ G.borderSupport A X := by simp [hcut]
  ext f
  constructor
  · intro hf
    rcases Finset.mem_insert.mp hf with h|h
    · subst f
      exact G.borderSupport_subset A X hem
    · rcases Finset.mem_union.mp h with h|h
      · exact G.insideSupport_subset A X h
      · exact G.outsideSupport_subset A X h
  · intro hf
    by_cases h₀ : G.vertex f false ∈ X <;> by_cases h₁ : G.vertex f true ∈ X
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [insideSupport,hf,h₀,h₁]))
    · have hb : f ∈ G.borderSupport A X := by simp [borderSupport,hf,h₀,h₁]
      rw [hcut] at hb
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hb))
    · have hb : f ∈ G.borderSupport A X := by simp [borderSupport,hf,h₀,h₁]
      rw [hcut] at hb
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hb))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [outsideSupport,hf,h₀,h₁]))

/-- Glue waterings of the two induced shores of a single-edge cut. -/
theorem watering_glue_single_cut {A : Finset E} {X : Finset V} {e : E}
    (hcut : G.borderSupport A X = {e}) (hmax : ∀ v, G.supportDegree A v ≤ 3)
    (w : G.WateringOn (G.insideSupport A X)) (z : G.WateringOn (G.outsideSupport A X)) :
    ∃ f : G.WateringOn A, f.binarySupport = w.binarySupport ∪ z.binarySupport := by
  classical
  let B := G.insideSupport A X
  let D := G.outsideSupport A X
  have he : e ∈ G.borderSupport A X := by simp [hcut]
  have hsep : G.VertexSeparated B D := G.vertexSeparated_inside_outside A X
  have hj : insert e (B ∪ D) = A := G.insert_inside_outside_of_boundary_single hcut
  have hE : e ∉ B ∪ D := by
    intro hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact G.inside_not_mem_border hh he
    · exact G.outside_disjoint_border hh he
  have hneq : G.vertex e false ≠ G.vertex e true := by
    intro h
    exact (Finset.mem_filter.mp he).2 (by rw [h])
  have hdeg (v : V) : G.incidenceDegree e v + G.supportDegree (B ∪ D) v ≤ 3 := by
    have h := hmax v
    rw [← hj] at h
    simpa [supportDegree, Finset.sum_insert hE] using h
  have hB (b : Bool) : G.supportDegree B (G.vertex e b) ≤ 2 := by
    have h := (G.supportDegree_mono (Finset.subset_union_left (s₁ := B) (s₂ := D)) (G.vertex e b))
    have h' := hdeg (G.vertex e b)
    have hf := G.incidenceDegree_pos_of_end e b
    omega
  have hD (b : Bool) : G.supportDegree D (G.vertex e b) ≤ 2 := by
    have h := (G.supportDegree_mono (Finset.subset_union_right (s₁ := B) (s₂ := D)) (G.vertex e b))
    have h' := hdeg (G.vertex e b)
    have hf := G.incidenceDegree_pos_of_end e b
    omega
  by_cases hm : G.vertex e false ∈ X
  · have hn : G.vertex e true ∉ X := fun hv => (Finset.mem_filter.mp he).2
      (propext ⟨fun _ => hv,fun _ => hm⟩)
    have hd : G.supportDegree D (G.vertex e false) = 0 := G.supportDegree_outside_zero_of_mem A X hm
    have hb : G.supportDegree B (G.vertex e true) = 0 := G.supportDegree_inside_zero_of_notMem A X hn
    have h := G.watering_glue_bridge w z hsep e hE hneq (hB false) hd hb (hD true)
    change ∃ f : G.WateringOn (insert e (B ∪ D)),
      f.binarySupport = w.binarySupport ∪ z.binarySupport at h
    rwa [hj] at h
  · have hn : G.vertex e true ∈ X := by
      by_contra h
      exact (Finset.mem_filter.mp he).2 (propext ⟨fun x => (hm x).elim,fun x => (h x).elim⟩)
    have hb : G.supportDegree B (G.vertex e false) = 0 := G.supportDegree_inside_zero_of_notMem A X hm
    have hd : G.supportDegree D (G.vertex e true) = 0 := G.supportDegree_outside_zero_of_mem A X hn
    have hs : G.VertexSeparated D B := fun v => (hsep v).symm
    have hE' : e ∉ D ∪ B := by simpa [Finset.union_comm] using hE
    have h := G.watering_glue_bridge z w hs e hE' hneq (hD false) hb hd (hB true)
    change ∃ f : G.WateringOn (insert e (D ∪ B)),
      f.binarySupport = z.binarySupport ∪ w.binarySupport at h
    rw [Finset.union_comm D B, hj, Finset.union_comm z.binarySupport w.binarySupport] at h
    exact h

end Flow8.SignedGraph
