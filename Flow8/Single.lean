import Flow8.OneVertex
import Flow8.Partition
import Flow8.BalanceCuts

namespace Flow8.CutPiece

open SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Removing the port vertex from a one-port cubic shore can leave at most
two exits. Minimality of the shore therefore makes the shore a singleton. -/
theorem single_shape (G : SignedGraph V E) (S : Finset V)
    (hc : G.underlying.Connected) (h3 : G.Cubic) (hs : G.CutPiece S)
    (hcut : (G.boundary S).card = 1) :
    ∃ u : V, S = {u} := by
  classical
  obtain ⟨port, hport⟩ := Finset.card_eq_one.mp hcut
  have hportmem : port ∈ G.boundary S := by simp [hport]
  rw [G.mem_boundary_iff] at hportmem
  have hside : ∃ b : Bool, G.vertex port b ∈ S ∧ G.vertex port (!b) ∉ S := by
    by_cases h : G.vertex port false ∈ S
    · refine ⟨false, h, ?_⟩
      intro hh
      exact hportmem (propext ⟨fun _ => hh, fun _ => h⟩)
    · refine ⟨true, ?_, h⟩
      by_contra hh
      exact hportmem (propext ⟨fun x => (h x).elim, fun x => (hh x).elim⟩)
  obtain ⟨b, hu, hfar⟩ := hside
  let u := G.vertex port b
  let Y := S.erase u
  refine ⟨u, ?_⟩
  by_contra hn
  have hY : Y.Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    apply hn
    change S.erase u = ∅ at hno
    have he : insert u (S.erase u) = S := Finset.insert_erase hu
    simpa [hno] using he.symm
  have hYproper : Y ≠ Finset.univ := by
    intro h
    have hnot : u ∉ Y := Finset.notMem_erase u S
    exact hnot (h.symm ▸ Finset.mem_univ u)
  have hpos := G.boundary_card_pos_of_connected hc hY hYproper
  have hdiff (e : E) (he : e ∈ G.boundary Y) : e ≠ port := by
    intro he'
    subst e
    apply G.mem_boundary_iff.mp he
    cases b <;> simp_all [Y, u]
  have hnear (e : E) (he : e ∈ G.boundary Y) :
      G.vertex e false = u ∨ G.vertex e true = u := by
    by_contra! hne
    apply G.mem_boundary_iff.mp he
    have hn2 : e ∉ G.boundary S := by simp [hport, hdiff e he]
    have h : (G.vertex e false ∈ S) = (G.vertex e true ∈ S) :=
      not_not.mp (fun h => hn2 (G.mem_boundary_iff.mpr h))
    simpa [Y, hne.1, hne.2] using h
  let incs := (Finset.univ : Finset (Incidence E)).filter fun i => G.atVertex i = u
  let a : Incidence E := (port,b)
  have ha : a ∈ incs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hcard : incs.card = 3 := h3 u
  let send (e : E) : Incidence E := (e, if G.vertex e false = u then false else true)
  have hle : (G.boundary Y).card ≤ (incs.erase a).card := by
    apply Finset.card_le_card_of_injOn send
    · intro e he
      have he' : e ∈ G.boundary Y := he
      apply Finset.mem_erase.mpr
      refine ⟨fun eq => hdiff e he' (congrArg Prod.fst eq), ?_⟩
      have hnear' := hnear e he'
      by_cases heq : G.vertex e false = u
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [SignedGraph.atVertex,send,heq]⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          simp [SignedGraph.atVertex,send,heq,hnear'.resolve_left heq]⟩
    · intro e _ f _ he
      exact congrArg Prod.fst he
  rw [Finset.card_erase_of_mem ha, hcard] at hle
  exact hs.2 Y (Finset.erase_ssubset hu) ⟨hY, hYproper, by omega⟩

/-- Cut-piece extension (1). Unbalance of the piece suffices to show
that the loop at its only vertex is negative. -/
theorem single_extension_of_unbalanced (G : SignedGraph V E) (S : Finset V)
    (hc : G.underlying.Connected) (h3 : G.Cubic)
    (hunbalanced : ¬ ∃ σ, G.SwitchesPositive S σ)
    (hs : G.CutPiece S) (port : E) (hcut : G.boundary S = {port})
    (s : ℤ) (hlight : Light s) :
    ∃ x : E → ℤ, G.LocalFlow (↑S : Set V) 8 x ∧ x port = s := by
  classical
  obtain ⟨u, rfl⟩ := single_shape G S hc h3 hs (by simp [hcut])
  have hportmem : port ∈ G.boundary {u} := by simp [hcut]
  have hdiff := G.mem_boundary_iff.mp hportmem
  simp only [Finset.mem_singleton] at hdiff
  have hside : ∃ b : Bool, G.vertex port b = u ∧ G.vertex port (!b) ≠ u := by
    by_cases h : G.vertex port false = u
    · refine ⟨false, h, ?_⟩
      intro hh
      exact hdiff (propext ⟨fun _ => hh, fun _ => h⟩)
    · refine ⟨true, ?_, h⟩
      by_contra hh
      exact hdiff (propext ⟨fun x => (h x).elim, fun x => (hh x).elim⟩)
  obtain ⟨b, hb, hb'⟩ := hside
  let incs := (Finset.univ : Finset (Incidence E)).filter fun i => G.atVertex i = u
  have hcard : incs.card = 3 := h3 u
  have hother : ∃ i ∈ incs, i ≠ (port,b) := by
    by_contra! h
    have hle : incs.card ≤ ({(port,b)} : Finset (Incidence E)).card :=
      Finset.card_le_card (fun i hi => Finset.mem_singleton.mpr (h i hi))
    simp [hcard] at hle
  obtain ⟨⟨loop,c⟩, hi, hne⟩ := hother
  have hc' : G.vertex loop c = u := (Finset.mem_filter.mp hi).2
  have hlp : loop ≠ port := by
    intro heq
    subst loop
    cases c <;> cases b <;> simp_all
  have hequal : (G.vertex loop false = u) = (G.vertex loop true = u) := by
    by_contra hn
    have hmem : loop ∈ G.boundary {u} :=
      G.mem_boundary_iff.mpr (by simpa only [Finset.mem_singleton] using hn)
    rw [hcut, Finset.mem_singleton] at hmem
    exact hlp hmem
  have hl₀ : G.vertex loop false = u := by
    cases c
    · exact hc'
    · exact hequal.symm ▸ hc'
  have hl₁ : G.vertex loop true = u := hequal ▸ hl₀
  let required : Finset (Incidence E) := {(loop,false), (loop,true), (port,b)}
  have hreq : required ⊆ incs := by
    intro a ha
    simp only [required, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl₀⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have hreq_card : required.card = 3 := by
    simp [required, Finset.card_insert_of_notMem, hlp]
  have hincs : required = incs :=
    Finset.eq_of_subset_of_card_le hreq (by rw [hcard, hreq_card])
  have honly (e : E) (h : Bool) (he : G.vertex e h = u) : e = loop ∨ e = port := by
    have hm : (e,h) ∈ incs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    rw [← hincs] at hm
    simp only [required, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨hd,_⟩ | ⟨hd,_⟩ | ⟨hd,_⟩
    · exact Or.inl hd
    · exact Or.inl hd
    · exact Or.inr hd
  have hl : G.negative loop := by
    by_contra hnonneg
    apply hunbalanced
    refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, ?_⟩
    intro e he₀ he₁
    simp only [Finset.mem_singleton] at he₀ he₁
    rcases honly e false he₀ with he | he
    · subst e
      cases hfl : G.outward loop false <;> cases htr : G.outward loop true <;>
        simp_all [SignedGraph.negative, SignedGraph.sign]
    · subst e
      cases b <;> simp_all
  simpa using one_vertex_extension G u loop port hlp b hl₀ hl₁ hl hb hb'
    honly s hlight

/-- In the global assembly, flow-admissibility implies unbalance on
each side of a bridge. Keep the original interface for that application. -/
theorem single_extension (G : SignedGraph V E) (S : Finset V)
    (hc : G.underlying.Connected) (h3 : G.Cubic) (ha : G.FlowAdmissible)
    (hs : G.CutPiece S) (port : E) (hcut : G.boundary S = {port})
    (s : ℤ) (hlight : Light s) :
    ∃ x : E → ℤ, G.LocalFlow (↑S : Set V) 8 x ∧ x port = s :=
  single_extension_of_unbalanced G S hc h3 (G.not_switch_positive_single hcut ha)
    hs port hcut s hlight

end Flow8.CutPiece
