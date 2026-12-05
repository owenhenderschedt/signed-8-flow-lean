import Flow8.DevosSeed.ContractReachability

/-! Contracting the complement of a series class yields a concrete cyclic
quotient. No parity or topology premise is hidden in the contraction. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

/-- An alternative path between the endpoints of a series edge must use
every other edge in the class. -/
theorem not_reachable_avoiding_series_pair {A : Finset E} {e f : E}
    (he : e ∈ A) (hf : f ∈ G.seriesClass A e) (hne : e ≠ f) :
    ¬ (G.underlyingOn (↑((A.erase e).erase f) : Set E)).Reachable
      (G.vertex e false) (G.vertex e true) := by
  classical
  intro hr
  let B := (A.erase e).erase f
  have hs : B ⊆ A := (Finset.erase_subset f _).trans (Finset.erase_subset e _)
  have hB : e ∉ B := by simp [B]
  obtain ⟨C,hCA,hCE,hCE',hCB⟩ := G.exists_evenOn_of_alternate he hs hB hr
  have hfC := ((G.mem_seriesClass.mp hf).2 C hCA hCE).mp hCE'
  have h := hCB hfC
  simp [B,hne.symm] at h

/-- Outside the component graph's isolated vertices, all retained series
edges form exactly one concrete circuit. The theorem counts a two-edge
series class as a possible parallel-edge cycle. -/
theorem series_quotient_is_circuit {A : Finset E} (hBr : G.BridgelessOn A)
    (e : E) (he : e ∈ A) :
    let F := G.seriesClass A e
    let Q := G.supportQuotient (A \ F) F
    ∃ X, Q.CircuitOn Finset.univ X := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let Q := G.supportQuotient B F
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  have heF : e ∈ F := G.mem_seriesClass.mpr ⟨he,G.sameCycleCoordinate_refl A e⟩
  have F_sub : F ⊆ A := fun f hf => (G.mem_seriesClass.mp hf).1
  let c : ↥F := ⟨e,heF⟩
  let D : Finset (↥F) := Finset.univ.erase c
  have hu : B ∪ traceSupport D = A.erase e := by
    ext f
    have hD : f ∈ traceSupport D ↔ f ∈ F ∧ f ≠ e := by
      constructor
      · intro hf
        obtain ⟨d,hd,heq⟩ := (mem_traceSupport D _).mp hf
        refine ⟨heq ▸ d.property,?_⟩
        intro he'
        have hde : d = c := Subtype.ext (heq.trans he')
        exact (Finset.mem_erase.mp hd).1 hde
      · rintro ⟨hf,hfe⟩
        let d : ↥F := ⟨f,hf⟩
        refine (mem_traceSupport D _).mpr ⟨d,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
        exact fun h => hfe (congrArg Subtype.val h)
    rw [Finset.mem_union, hD, Finset.mem_erase]
    constructor
    · rintro (hb | ⟨hf,hn⟩)
      · obtain ⟨ha,hf⟩ := Finset.mem_sdiff.mp hb
        exact ⟨fun h => hf (h.symm ▸ heF),ha⟩
      · exact ⟨hn,F_sub hf⟩
    · rintro ⟨hn,ha⟩
      by_cases hf : f ∈ F
      · exact Or.inr ⟨hf,hn⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,hf⟩)
  have hRq : (Q.underlyingOn (↑D : Set (↥F))).Reachable (Q.vertex c false) (Q.vertex c true) := by
    exact (G.reachable_supportQuotient_iff B F D _ _).mpr (hu.symm ▸ hBr e he)
  obtain ⟨p,hv,hnd,hMem⟩ := Q.exists_actual_path_of_reachable D hRq
  have hcNo : c ∉ p.edges := fun h => (Finset.mem_erase.mp (hMem c h)).1 rfl
  have all : insert c p.edges.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    by_cases ha : a = c
    · simpa [ha]
    · by_contra absent
      have hf : a.val ∈ F := a.property
      have hne : e ≠ a.val := fun h => ha (Subtype.ext h.symm)
      have hPath := Q.reachable_of_actualWalk p.edges.toFinset p (fun a ha => List.mem_toFinset.mpr ha)
      have lift := (G.reachable_supportQuotient_iff B F p.edges.toFinset _ _).mp hPath
      apply (G.not_reachable_avoiding_series_pair he hf hne)
      apply lift.mono'
      apply G.underlyingOn_mono_finite
      intro f hf'
      apply Finset.mem_erase.mpr
      rcases Finset.mem_union.mp hf' with hb | hj
      · obtain ⟨hA,hF⟩ := Finset.mem_sdiff.mp hb
        exact ⟨fun hh => hF (hh.symm ▸ hf), Finset.mem_erase.mpr ⟨fun hh => hF (hh.symm ▸ heF),hA⟩⟩
      · obtain ⟨u,hu,hue⟩ := (mem_traceSupport _ _).mp hj
        have hne' : f ≠ a.val := by
          intro hh
          have heq : u = a := Subtype.ext (hue.trans hh)
          exact absent (heq ▸ Finset.mem_insert_of_mem hu)
        refine ⟨hne', Finset.mem_erase.mpr ⟨?_,hue ▸ F_sub u.property⟩⟩
        intro hh
        have heq : u = c := Subtype.ext (hue.trans hh)
        exact hcNo (List.mem_toFinset.mp (heq ▸ hu))
  have circ := Q.circuitOn_insert_closing c p hv hnd hcNo
  rw [all] at circ
  exact ⟨_,circ⟩

end Flow8.SignedGraph
