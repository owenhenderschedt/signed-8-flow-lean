import Flow8.DevosSeed.ClaimNineLinkParity

/-! Retyping selected quotient edges while preserving the exact original
edge labels. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {B F : Finset E}

@[simp] lemma projectSupport_traceSupport (D : Finset ↥F) : projectSupport F (traceSupport D) = D := by
  classical
  ext f
  simp only [mem_projectSupport,mem_traceSupport]
  exact ⟨fun ⟨g,hg,h⟩ => (Subtype.ext h : g = f) ▸ hg,fun h => ⟨f,h,rfl⟩⟩

lemma traceSupport_mono {C D : Finset ↥F} (h : C ⊆ D) : traceSupport C ⊆ traceSupport D := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := (mem_traceSupport _ _).mp he
  exact (mem_traceSupport _ _).mpr ⟨f,h hf,rfl⟩

lemma traceSupport_ssubset {C D : Finset ↥F} (h : C ⊂ D) : traceSupport C ⊂ traceSupport D := by
  apply Finset.ssubset_iff_subset_ne.mpr ⟨traceSupport_mono h.le,?_⟩
  intro he
  exact h.ne (by simpa using congrArg (projectSupport F) he)

lemma traceSupport_subset (D : Finset ↥F) : traceSupport D ⊆ F :=
  fun e he => by obtain ⟨f,_,rfl⟩ := (mem_traceSupport _ _).mp he; exact f.property

lemma underlyingOn_traceSupport_univ (D : Finset ↥F) :
    (G.supportQuotient B (traceSupport D)).underlyingOn (↑(Finset.univ : Finset ↥(traceSupport D)) : Set _) =
      (G.supportQuotient B F).underlyingOn (↑D : Set ↥F) := by
  ext x y
  constructor
  · rintro ⟨hn,e,_,b,h₀,h₁⟩
    obtain ⟨f,hf,hEq⟩ := (mem_traceSupport _ _).mp e.property
    exact ⟨hn,f,hf,b,by simpa only [supportQuotient,hEq] using h₀,by simpa only [supportQuotient,hEq] using h₁⟩
  · rintro ⟨hn,e,he,b,h₀,h₁⟩
    let d : ↥(traceSupport D) := ⟨e.val,(mem_traceSupport _ _).mpr ⟨e,he,rfl⟩⟩
    exact ⟨hn,d,Finset.mem_univ _,b,h₀,h₁⟩

lemma endpoint_inside_traceSupport {D : Finset ↥F} {X : Finset (G.supportComponent B)}
    (h : D ⊆ (G.supportQuotient B F).edgesInside D X) :
    (Finset.univ : Finset ↥(traceSupport D)) ⊆ (G.supportQuotient B (traceSupport D)).edgesInside Finset.univ X := by
  intro e he
  obtain ⟨f,hf,hEq⟩ := (mem_traceSupport D e.val).mp e.property
  have hh := ((G.supportQuotient B F).mem_edgesInside.mp (h hf)).2
  apply (G.supportQuotient B (traceSupport D)).mem_edgesInside.mpr
  exact ⟨he,by simpa only [supportQuotient,hEq] using hh⟩

/-- An edge-supported concrete quotient circuit can use only the type
of its exact retained edge IDs. -/
theorem circuitOn_traceSupport {D : Finset ↥F} {X : Finset (G.supportComponent B)}
    (hC : (G.supportQuotient B F).CircuitOn D X) :
    (G.supportQuotient B (traceSupport D)).CircuitOn Finset.univ X := by
  refine ⟨hC.nonempty,G.endpoint_inside_traceSupport hC.inside,?_,?_⟩
  · unfold ConnectedOn
    rw [G.underlyingOn_traceSupport_univ D]
    exact hC.connected
  · intro k hk
    rw [← G.degree_project_self (B := B) (traceSupport_subset D) k,projectSupport_traceSupport]
    exact hC.degree k hk

lemma negativeParityOn_traceSupport (D : Finset ↥F) :
    G.negativeParityOn (traceSupport D) = (G.supportQuotient B F).negativeParityOn D := by
  classical
  simp only [negativeParityOn_eq_sum,traceSupport,Finset.sum_map]
  rfl

lemma underlyingOn_traceSupport_erase (D : Finset ↥F) (e : ↥(traceSupport D))
    (f : ↥F) (hE : f.val = e.val) :
    (G.supportQuotient B (traceSupport D)).underlyingOn
      (↑((Finset.univ : Finset ↥(traceSupport D)).erase e) : Set _) =
      (G.supportQuotient B F).underlyingOn (↑(D.erase f) : Set ↥F) := by
  classical
  ext x y
  constructor
  · rintro ⟨hn,e',he',b,h₀,h₁⟩
    obtain ⟨f',hf',hEq⟩ := (mem_traceSupport _ _).mp e'.property
    have hfN : f' ≠ f := fun h => (Finset.mem_erase.mp he').1 (Subtype.ext (hEq.symm.trans ((congrArg Subtype.val h).trans hE)))
    exact ⟨hn,f',Finset.mem_erase.mpr ⟨hfN,hf'⟩,b,
      by simpa only [supportQuotient,hEq] using h₀,by simpa only [supportQuotient,hEq] using h₁⟩
  · rintro ⟨hn,f',hf',b,h₀,h₁⟩
    let e' : ↥(traceSupport D) := ⟨f'.val,(mem_traceSupport _ _).mpr ⟨f',Finset.mem_of_mem_erase hf',rfl⟩⟩
    have hNe : e' ≠ e := fun h => (Finset.mem_erase.mp hf').1 (Subtype.ext ((congrArg Subtype.val h).trans hE.symm))
    exact ⟨hn,e',Finset.mem_erase.mpr ⟨hNe,Finset.mem_univ _⟩,b,h₀,h₁⟩

lemma bridgelessOn_traceSupport {D : Finset ↥F} (hBr : (G.supportQuotient B F).BridgelessOn D) :
    (G.supportQuotient B (traceSupport D)).BridgelessOn Finset.univ := by
  intro e he
  obtain ⟨f,hf,hE⟩ := (mem_traceSupport _ _).mp e.property
  rw [G.underlyingOn_traceSupport_erase D e f hE]
  simpa only [supportQuotient,hE] using hBr f hf

end Flow8.SignedGraph
