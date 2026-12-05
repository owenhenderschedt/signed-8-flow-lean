import Flow8.CutPieceSetup

open scoped BigOperators

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
variable (G : SignedGraph V E)

section Profiles

variable (fixed : V → ℤ) (r : G.SubdivisionEdge → Fin 5)

local notation "N" => G.subdivisionNetwork fixed r

private theorem exit_of_label (S T : Finset G.SubdivisionVertex)
    (c : ((N).rest S T).ConnectedComponent) (i : G.SubdivisionEdge × Bool)
    (hi : ((N).profile S T) ((N).ends i.1 i.2) = .inr c)
    (ho : ((N).profile S T) ((N).ends i.1 (!i.2)) ≠ .inr c) :
    i ∈ (N).exits ((N).profile S T) c := by
  classical
  rcases i with ⟨e,b⟩
  have h := representativeCapacity_pos (r e)
  unfold FactorNetwork.exits
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hi, ?_⟩
  cases hside : ((N).profile S T) ((N).ends e (!b)) with
  | inl b' => cases b' <;> simp
  | inr c' =>
    obtain ⟨hw,_⟩ := ((N).profile_inr_iff S T _ _).mp hside
    exact (ho ((N).profile_inr_of_edge S T hw h rfl rfl hi)).elim

/-- The original vertices of a subdivision component. -/
noncomputable def originalCell (S T : Finset G.SubdivisionVertex)
    (c : ((N).rest S T).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v => (N).profile S T (.inl v) = .inr c

theorem mem_originalCell (S T : Finset G.SubdivisionVertex)
    (c : ((N).rest S T).ConnectedComponent) (v : V) :
    v ∈ G.originalCell fixed r S T c ↔ (N).profile S T (.inl v) = .inr c := by
  classical
  simp [originalCell]

/-- Cutting across an original edge is witnessed by one of its segments
crossing the subdivided cut. Different original edges give different
incidences of subdivision edges. -/
theorem boundary_originalCell_le_exits (S T : Finset G.SubdivisionVertex)
    (c : ((N).rest S T).ConnectedComponent) :
    (G.boundary (G.originalCell fixed r S T c)).card ≤
      ((N).exits ((N).profile S T) c).card := by
  classical
  let left := G.originalCell fixed r S T c
  let p := (N).profile S T
  let src : G.SubdivisionEdge → E := Sum.elim id Subtype.val
  have available (e : E) (he : e ∈ G.boundary left) :
      ∃ i ∈ (N).exits p c, src i.1 = e := by
    have hcross :
        (p (.inl (G.vertex e false)) = .inr c) ≠ (p (.inl (G.vertex e true)) = .inr c) := by
      simpa [boundary, left, G.mem_originalCell, p] using he
    by_cases h0 : p (.inl (G.vertex e false)) = .inr c
    · have h1 : p (.inl (G.vertex e true)) ≠ .inr c := fun h1 =>
        hcross (propext ⟨fun _ => h1, fun _ => h0⟩)
      by_cases hp : G.outward e false ≠ G.outward e true
      · let pe : G.PositiveEdge := ⟨e,hp⟩
        by_cases hm : p (.inr pe) = .inr c
        · refine ⟨(.inr pe, false), G.exit_of_label fixed r S T c _ ?_ ?_, rfl⟩
          · exact hm
          · exact h1
        · refine ⟨(.inl e, false), G.exit_of_label fixed r S T c _ ?_ ?_, rfl⟩
          · exact h0
          · simpa [subdivisionNetwork,subdivisionEnds,hp,pe,p] using hm
      · refine ⟨(.inl e, false), G.exit_of_label fixed r S T c _ ?_ ?_, rfl⟩
        · exact h0
        · simpa [subdivisionNetwork,subdivisionEnds,hp,p] using h1
    · have h1 : p (.inl (G.vertex e true)) = .inr c := by
        by_contra h1
        exact hcross (propext ⟨fun h => (h0 h).elim, fun h => (h1 h).elim⟩)
      by_cases hp : G.outward e false ≠ G.outward e true
      · let pe : G.PositiveEdge := ⟨e,hp⟩
        by_cases hm : p (.inr pe) = .inr c
        · refine ⟨(.inl e, true), G.exit_of_label fixed r S T c _ ?_ ?_, rfl⟩
          · simpa [subdivisionNetwork,subdivisionEnds,hp,pe,p] using hm
          · exact h0
        · refine ⟨(.inr pe, true), G.exit_of_label fixed r S T c _ ?_ ?_, rfl⟩
          · exact h1
          · exact hm
      · refine ⟨(.inl e, true), G.exit_of_label fixed r S T c _ ?_ ?_, rfl⟩
        · simpa [subdivisionNetwork,subdivisionEnds,hp,p] using h1
        · exact h0
  let select (e : E) : G.SubdivisionEdge × Bool :=
    if h : e ∈ G.boundary left then (available e h).choose else (.inl e,false)
  have hmap (e : E) (he : e ∈ G.boundary left) :
      select e ∈ (N).exits p c ∧ src (select e).1 = e := by
    simpa only [select, dif_pos he] using (available e he).choose_spec
  apply Finset.card_le_card_of_injOn select
  · intro e he
    exact (hmap e he).1
  · intro e he g hg h
    exact (hmap e he).2.symm.trans (h ▸ (hmap g hg).2)

/-- If every original vertex lies in a component, any absent subdivision
vertex supplies both crossing edges. -/
theorem two_exits_of_midpoint_outside
    (S T : Finset G.SubdivisionVertex) (c : ((N).rest S T).ConnectedComponent)
    (a : G.PositiveEdge)
    (h0 : (N).profile S T (.inl (G.vertex a false)) = .inr c)
    (h1 : (N).profile S T (.inl (G.vertex a true)) = .inr c)
    (ha : (N).profile S T (.inr a) ≠ .inr c) :
    2 ≤ ((N).exits ((N).profile S T) c).card := by
  classical
  let i₀ : G.SubdivisionEdge × Bool := (.inl a,false)
  let i₁ : G.SubdivisionEdge × Bool := (.inr a,true)
  have h₀ : i₀ ∈ (N).exits ((N).profile S T) c := by
    apply G.exit_of_label fixed r S T c
    · exact h0
    · simpa [subdivisionNetwork,subdivisionEnds,i₀,a.property] using ha
  have h₁ : i₁ ∈ (N).exits ((N).profile S T) c :=
    G.exit_of_label fixed r S T c i₁ h1 ha
  have hsubset : {i₀, i₁} ⊆ (N).exits ((N).profile S T) c := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · simpa [hi] using h₀
    · simpa [Finset.mem_singleton.mp hi] using h₁
  simpa [i₀,i₁,Finset.card_insert_of_notMem] using Finset.card_le_card hsubset

private theorem other_of_midpoint (a : G.PositiveEdge) (j : G.SubdivisionEdge) (b : Bool)
    (h : G.subdivisionEnds j b = .inr a) :
    ∃ v : V, G.subdivisionEnds j (!b) = .inl v := by
  rcases j with e | q <;> cases b
  · simp [subdivisionEnds] at h
  · exact ⟨G.vertex e false,rfl⟩
  · exact ⟨G.vertex q true,rfl⟩
  · simp [subdivisionEnds] at h

/-- A component containing no original vertex consists of a single
subdivision vertex, whose two neighbors are in the removed shores. -/
theorem only_midpoint_component (S T : Finset G.SubdivisionVertex)
    (c : ((N).rest S T).ConnectedComponent) (h : (G.originalCell fixed r S T c) = ∅) :
    ∃ a : G.PositiveEdge,
      (∀ v, (N).profile S T v = .inr c ↔ v = .inr a) ∧
      ∀ b : Bool, ∃ side : Bool, (N).profile S T (.inl (G.vertex a b)) = .inl side := by
  classical
  have noorig (v : V) : (N).profile S T (.inl v) ≠ .inr c := by
    intro hv
    have := (G.mem_originalCell fixed r S T c v).2 hv
    simp [h] at this
  obtain ⟨v,hv⟩ := c.nonempty_supp
  have hv' : (N).profile S T v.val = .inr c :=
    ((N).profile_inr_iff S T _ _).mpr ⟨v.property,hv⟩
  cases hval : v.val with
  | inl q => exact (noorig q (by simpa [hval] using hv')).elim
  | inr a =>
    have ha : (N).profile S T (.inr a) = .inr c := by simpa [hval] using hv'
    refine ⟨a, ?_, ?_⟩
    · intro w
      refine ⟨fun hw => ?_, fun he => by simpa [he] using ha⟩
      apply (N).profile_inr_isolated S T ha hw
      intro j b hm hj
      right
      by_contra hn
      obtain ⟨q,hq⟩ := G.other_of_midpoint a j b hj
      have hw' := (N).profile_inr_of_edge S T hn hm hj rfl ha
      exact noorig q (by simpa only [subdivisionNetwork,hq] using hw')
    · intro b
      cases hside : (N).profile S T (.inl (G.vertex a b)) with
      | inl side => exact ⟨side,rfl⟩
      | inr d =>
        obtain ⟨hrest,_⟩ := ((N).profile_inr_iff S T _ _).mp hside
        apply (noorig (G.vertex a b) _).elim
        cases b
        · apply (N).profile_inr_of_edge S T hrest (e := .inl a) (b := true)
            (representativeCapacity_pos _) _ _ ha
          · simp [subdivisionNetwork,subdivisionEnds,a.property]
          · rfl
        · exact (N).profile_inr_of_edge S T hrest (e := .inr a) (b := false)
            (representativeCapacity_pos _) rfl rfl ha

/-- A finite incidence sum at a subdivision vertex has exactly two terms,
regardless of whether both outside endpoints are the same original vertex. -/
theorem sum_midpoint_incidence (a : G.PositiveEdge) (f : G.SubdivisionEdge → G.SubdivisionVertex → ℤ) :
    (∑ j : G.SubdivisionEdge, ∑ b : Bool, if G.subdivisionEnds j b = .inr a then
      f j (G.subdivisionEnds j (!b)) else 0) =
      f (.inl a) (.inl (G.vertex a false)) + f (.inr a) (.inl (G.vertex a true)) := by
  classical
  have hm (e : E) : G.subdivisionEnds (.inl e) true = .inr a ↔ e = a.val := by
    by_cases h : G.outward e false ≠ G.outward e true
    · simp [subdivisionEnds, h, Subtype.ext_iff]
    · refine ⟨fun he => by simp [subdivisionEnds, h] at he, ?_⟩
      intro he
      subst e
      exact (h a.property).elim
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, hm]
  simp [subdivisionEnds]

end Profiles

end Flow8.SignedGraph
