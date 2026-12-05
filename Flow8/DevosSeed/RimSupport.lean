import Flow8.DevosSeed.ClaimTenGlue

/-! A uniform attachment support works both before and after the numerical
restriction to two negative links. -/

namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {k : ℕ} (S : SignedRim G A k)

noncomputable def linkSupport : Finset E := (Finset.univ : Finset (Fin k)).biUnion (fun i => (S.link i).edges.toFinset)

@[simp] lemma mem_linkSupport (e : E) : e ∈ S.linkSupport ↔ ∃ i, e ∈ (S.link i).edges := by
  classical
  simp [linkSupport]

noncomputable def attachmentSupport : Finset E := A \ (S.rim.edgeSupport ∪ S.linkSupport)

def NonInterlacingAttachments : Prop := NonInterlacing (fun i =>
  (G.underlyingOn (↑S.attachmentSupport : Set E)).connectedComponentMk (S.rim.v i))

@[simp] lemma mem_attachmentSupport (e : E) : e ∈ S.attachmentSupport ↔
    e ∈ A ∧ e ∉ S.rim.edgeSupport ∧ ∀ i, e ∉ (S.link i).edges := by
  classical
  simp [attachmentSupport]

lemma linkSupport_eq_two {i j : Fin k} (h : ∀ t, t = i ∨ t = j) :
    S.linkSupport = (S.link i).edges.toFinset ∪ (S.link j).edges.toFinset := by
  classical
  ext e
  simp only [S.mem_linkSupport,Finset.mem_union,List.mem_toFinset]
  constructor
  · rintro ⟨t,ht⟩
    rcases h t with he | he
    · exact Or.inl (he ▸ ht)
    · exact Or.inr (he ▸ ht)
  · rintro (hi | hj)
    · exact ⟨i,hi⟩
    · exact ⟨j,hj⟩

end Flow8.DevosSeed.LinkageObstruction.SignedRim

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A B F : Finset E} {k : ℕ}

theorem PositiveFibreRim.contradiction_of_nonInterlacing
    (M : G.PositiveFibreRim A B F k)
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hk : 2 ≤ k) (hNo : M.layout.NonInterlacingAttachments) : False := by
  classical
  obtain ⟨hk',j,hj,hRest⟩ := M.subdivision_counts_of_bad bad hk
  subst k
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, i ≠ j := by
    fin_cases j
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  have hAll (t : Fin 2) : t = i ∨ t = j := by
    fin_cases t <;> fin_cases i <;> fin_cases j <;> simp_all
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  have h := M.layout.linkSupport_eq_two hAll
  unfold SignedRim.NonInterlacingAttachments SignedRim.attachmentSupport at hNo
  rw [h] at hNo
  exact M.contradiction_of_one_subdivision_and_nonInterlacing bad hi (hRest i hi) hj hNo

end Flow8.SignedGraph
