import Flow8.DevosSeed.SeriesRouteParity

/-! Contributions to the removability of the sign-adjusted circuit. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F : Finset E} {k : G.supportComponent B}

local instance (e : E) : Decidable (G.negative e) :=
  inferInstanceAs (Decidable (G.outward e false = G.outward e true))

lemma compatible_of_ports {u v : V} (s : V → ℤ) (e : E)
    (h : (G.vertex e false = u ∧ G.vertex e true = v) ∨
      (G.vertex e false = v ∧ G.vertex e true = u)) :
    G.compatible s e ↔ if G.negative e then s u = -s v else s u = s v := by
  classical
  rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;>
    cases h' : G.outward e false <;> cases h'' : G.outward e true <;>
    simp [compatible,sign,negative,h₀,h₁,h',h''] <;> omega

/-- The local route either goes through a degree-two vertex or joins
both ends of a parallel edge of the opposite sign to one it uses. -/
def QuotientRoute.Contributes (R : G.QuotientRoute B F k) (A : Finset E) : Prop :=
  (∃ x ∈ R.walk.vertices, G.subgraphDegree A x = 2) ∨
  ∃ e ∈ A, ∃ f ∈ R.walk.edges,
    (G.negative e ∧ ¬ G.negative f) ∧
    ((G.vertex e false = G.vertex f false ∧ G.vertex e true = G.vertex f true) ∨
     (G.vertex e false = G.vertex f true ∧ G.vertex e true = G.vertex f false))

/-- The parallel-digon case. Both signs occur, so choose the positive
edge and retain the negative one as an incompatible chord. -/
theorem QuotientRoute.exists_contribution_of_two_vertices (R : G.QuotientRoute B F k)
    (hPorts : G.atVertex R.p₀ ≠ G.atVertex R.p₁)
    (hS : (G.supportFibre B k).card = 2) (hBA : B ⊆ A)
    (hUn : ¬ G.BalancedOn (G.edgesInside B (G.supportFibre B k)))
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    ∃ T : G.QuotientRoute B F k, Contributes G T A := by
  classical
  let u := G.atVertex R.p₀
  let v := G.atVertex R.p₁
  let S := G.supportFibre B k
  let I := G.edgesInside B S
  have hu : u ∈ S := G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₀).2
  have hv : v ∈ S := G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₁).2
  have hne : u ≠ v := hPorts
  have hSV : S = {u,v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact Finset.mem_singleton.mp hx ▸ hv
    · change S.card = 2 at hS
      rw [hS]
      simp [hne]
  have hEnds (e : E) (he : e ∈ I) :
      (G.vertex e false = u ∧ G.vertex e true = v) ∨
        (G.vertex e false = v ∧ G.vertex e true = u) := by
    have h := G.mem_edgesInside.mp he
    have hl := hLoop e (hBA h.1)
    have h₀ := h.2.1
    have h₁ := h.2.2
    change G.vertex e false ∈ S at h₀
    change G.vertex e true ∈ S at h₁
    rw [hSV] at h₀ h₁
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₀ h₁
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
    · exact (hl (h₀.trans h₁.symm)).elim
    · exact Or.inl ⟨h₀,h₁⟩
    · exact Or.inr ⟨h₀,h₁⟩
    · exact (hl (h₀.trans h₁.symm)).elim
  have hexP : ∃ e ∈ I, ¬ G.negative e := by
    by_contra! hn
    apply hUn
    let s : V → ℤ := fun x => if x = u then 1 else -1
    refine ⟨s, fun x => by unfold s; split <;> simp, ?_⟩
    intro e he
    rw [G.compatible_of_ports s e (hEnds e he)]
    simp [hn e he,s,Ne.symm hne]
  have hexN : ∃ e ∈ I, G.negative e := by
    by_contra! hn
    apply hUn
    refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
    intro e he
    rw [G.compatible_of_ports (fun _ => 1) e (hEnds e he)]
    simp [hn e he]
  obtain ⟨p,hp,hpN⟩ := hexP
  obtain ⟨n,hn,hnN⟩ := hexN
  have hparallel : (G.vertex n false = G.vertex p false ∧ G.vertex n true = G.vertex p true) ∨
      (G.vertex n false = G.vertex p true ∧ G.vertex n true = G.vertex p false) := by
    rcases hEnds p hp with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> rcases hEnds n hn with ⟨g₀,g₁⟩ | ⟨g₀,g₁⟩ <;>
      simp [h₀,h₁,g₀,g₁]
  have use (b : Bool) (h₀ : G.vertex p b = u) (h₁ : G.vertex p (!b) = v) :
      ∃ T : G.QuotientRoute B F k, Contributes G T A := by
    let path : G.ActualWalk u v := (Remaining.Data.Walk.cons p b (.nil _)).cast h₀ h₁
    have hV : path.vertices = [u,v] := by simp [path,Remaining.Data.Walk.vertices,h₀,h₁]
    have hE : path.edges = [p] := by simp [path,Remaining.Data.Walk.edges]
    have hB (e : E) (he : e ∈ path.edges) : e ∈ B := by
      rw [hE,List.mem_singleton] at he
      exact he.symm ▸ (G.mem_edgesInside.mp hp).1
    let T := R.repath G path (by simp [hV,hne]) (by simp [hE]) hB
    refine ⟨T,Or.inr ⟨n,hBA (G.mem_edgesInside.mp hn).1,p,?_,⟨hnN,hpN⟩,hparallel⟩⟩
    change p ∈ path.edges
    simp [hE]
  rcases hEnds p hp with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact use false h₀ h₁
  · exact use true h₁ h₀

lemma QuotientRoute.contributes_free_item (R : G.QuotientRoute B F k)
    (hR : Contributes G R A) {Y : Finset V} {s : V → ℤ}
    (hY : ∀ v ∈ R.walk.vertices, v ∈ Y)
    (hC : ∀ e ∈ R.walk.edges, G.compatible s e) (hs : ∀ v, s v = 1 ∨ s v = -1) :
    (∃ v ∈ Y.filter (fun v => G.subgraphDegree A v = 2), G.supportComponentOf B v = k) ∨
    (∃ e ∈ G.incompatibleInside A Y s, G.supportComponentOf B (G.vertex e false) = k) := by
  classical
  rcases hR with ⟨v,hv,hd⟩ | ⟨e,he,f,hf,⟨hN,hP⟩,hPar⟩
  · exact Or.inl ⟨v,Finset.mem_filter.mpr ⟨hY v hv,hd⟩,R.confined v hv⟩
  · have h₀ := R.walk.end_mem_vertices_of_edge hf false
    have h₁ := R.walk.end_mem_vertices_of_edge hf true
    have hEq : s (G.vertex f false) = s (G.vertex f true) := by
      have h := (G.compatible_of_ports s f (Or.inl ⟨rfl,rfl⟩)).mp (hC f hf)
      simpa [hP] using h
    have hInc : ¬ G.compatible s e := by
      intro h
      have hn := (G.compatible_of_ports s e hPar).mp h
      simp only [hN,if_true] at hn
      rcases hs (G.vertex f false) with h₁' | h₁' <;> omega
    have hM₀ : G.vertex e false ∈ R.walk.vertices := by
      rcases hPar with ⟨h,_⟩ | ⟨h,_⟩
      · exact h.symm ▸ h₀
      · exact h.symm ▸ h₁
    have hM₁ : G.vertex e true ∈ R.walk.vertices := by
      rcases hPar with ⟨_,h⟩ | ⟨_,h⟩
      · exact h.symm ▸ h₁
      · exact h.symm ▸ h₀
    exact Or.inr ⟨e,Finset.mem_filter.mpr ⟨G.mem_edgesInside.mpr ⟨he,hY _ hM₀,hY _ hM₁⟩,hInc⟩,
      R.confined _ hM₀⟩

end Flow8.SignedGraph
