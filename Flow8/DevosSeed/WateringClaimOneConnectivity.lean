import Flow8.DevosSeed.WateringClaimOne

/-! The vertex-deletion form of 2-connectivity in Claim 1.
The proof counts the incidences at the deleted vertex, so it does not
collapse distinct parallel edges. -/

namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {t : Option (ZMod 2)}
variable (bad : G.MinimalBadWatering G.WateringWitnessOn A t)

namespace MinimalBadWatering

include bad

theorem border_nonempty_of_active_opposite {S : Finset V} {u v : V}
    (hu : u ∈ G.wateringVertices A) (hv : v ∈ G.wateringVertices A)
    (hS : u ∈ S) (hT : v ∉ S) : (G.borderSupport A S).Nonempty := by
  classical
  by_contra h
  have h0 := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable A (bad.active_reachable hu hv)
  have hv := G.actual_walk_stays_on_shore (A := A) (X := S) p
    (fun e he => ⟨hp e he, by simp [h0]⟩) v p.end_mem_vertices
  exact hT (hv.mpr hS)

private theorem border_card_ge_two_of_active_opposite {S : Finset V} {u v : V}
    (hu : u ∈ G.wateringVertices A) (hv : v ∈ G.wateringVertices A)
    (hS : u ∈ S) (hT : v ∉ S) : 2 ≤ (G.borderSupport A S).card := by
  have h0 := Finset.card_pos.mpr (bad.border_nonempty_of_active_opposite hu hv hS hT)
  have h1 := bad.no_single_cut S
  omega

/-- Removing any single vertex leaves the remaining nonempty active shore
connected. This is the part of 2-connectivity needed for the path lemmas. -/
theorem connected_active_after_erase (v : V)
    (hN : ((G.wateringVertices A).erase v).Nonempty) :
    G.ConnectedOn A ((G.wateringVertices A).erase v) := by
  classical
  let X := G.wateringVertices A
  let Y := X.erase v
  let Q := (G.underlyingOn (↑A : Set E)).induce (↑Y : Set V)
  have hN' : Nonempty (↑Y : Set V) := by
    obtain ⟨u,hu⟩ := hN
    exact ⟨⟨u,hu⟩⟩
  letI : Nonempty (↑Y : Set V) := hN'
  change Q.Connected
  refine ⟨?_⟩
  intro a b
  by_contra hmiss
  let W : Finset V := Y.filter fun w => ∃ hw : w ∈ Y, Q.Reachable a ⟨w,hw⟩
  let Z : Finset V := Y \ W
  have hW (w : V) : w ∈ W ↔ ∃ hw : w ∈ Y, Q.Reachable a ⟨w,hw⟩ := by
    simp only [W,Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨h.choose,h⟩⟩
  have hWS : W ⊆ Y := Finset.filter_subset _ _
  have hZS : Z ⊆ Y := Finset.sdiff_subset
  have hWZ : Disjoint W Z := Finset.disjoint_left.mpr
    (fun _ hw hz => (Finset.mem_sdiff.mp hz).2 hw)
  have hAw : a.val ∈ W := (hW a.val).mpr ⟨a.property,.refl _⟩
  have hBn : b.val ∉ W := fun h => hmiss ((hW b.val).mp h).choose_spec
  have hBz : b.val ∈ Z := Finset.mem_sdiff.mpr ⟨b.property,hBn⟩
  have hAz : a.val ∉ Z := fun hz => Finset.disjoint_left.mp hWZ hAw hz
  have hVa : a.val ∈ X := Finset.mem_of_mem_erase a.property
  have hVb : b.val ∈ X := Finset.mem_of_mem_erase b.property
  have hW2 := bad.border_card_ge_two_of_active_opposite hVa hVb hAw hBn
  have hZ2 := bad.border_card_ge_two_of_active_opposite hVb hVa hBz hAz
  have hNone (e : E) (he : e ∈ A) (i : Bool)
      (hw : G.vertex e i ∈ W) (hz : G.vertex e (!i) ∈ Z) : False := by
    obtain ⟨h0,hr⟩ := (hW _).mp hw
    have h1 : G.vertex e (!i) ∈ Y := hZS hz
    have hn : G.vertex e i ≠ G.vertex e (!i) := fun h =>
      Finset.disjoint_left.mp hWZ (h ▸ hw) hz
    have hadj : Q.Adj ⟨G.vertex e i,h0⟩ ⟨G.vertex e (!i),h1⟩ :=
      ⟨hn,e,he,i,rfl,rfl⟩
    exact (Finset.mem_sdiff.mp hz).2 ((hW _).mpr ⟨h1,hr.trans hadj.reachable⟩)
  have hOuterW (e : E) (he : e ∈ G.borderSupport A W) : G.outsideVertex W e = v := by
    by_contra h
    let i := G.outsideEnd W e
    have hf := G.borderSupport_subset A W he
    have hn := G.outsideVertex_not_mem he
    have hi := G.outsideEnd_other_inside he
    have hy : G.vertex e i ∈ Y := Finset.mem_erase.mpr
      ⟨h, G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end hf i)⟩
    have hz : G.vertex e i ∈ Z := Finset.mem_sdiff.mpr ⟨hy,hn⟩
    exact hNone e hf (!i) hi (by simpa using hz)
  have hOuterZ (e : E) (he : e ∈ G.borderSupport A Z) : G.outsideVertex Z e = v := by
    by_contra h
    let i := G.outsideEnd Z e
    have hf := G.borderSupport_subset A Z he
    have hn := G.outsideVertex_not_mem he
    have hi := G.outsideEnd_other_inside he
    have hy : G.vertex e i ∈ Y := Finset.mem_erase.mpr
      ⟨h, G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end hf i)⟩
    have hw : G.vertex e i ∈ W := by
      by_contra hx
      exact hn (Finset.mem_sdiff.mpr ⟨hy,hx⟩)
    exact hNone e hf i hw hi
  have hz_not_v : v ∉ Z := fun hz => (Finset.mem_erase.mp (hZS hz)).1 rfl
  have hw_not_v : v ∉ W := fun hw => (Finset.mem_erase.mp (hWS hw)).1 rfl
  have hDisj : Disjoint (G.borderSupport A W) (G.borderSupport A Z) := by
    apply Finset.disjoint_left.mpr
    intro e heW heZ
    have hAt := hOuterW e heW
    have hIn := G.outsideEnd_other_inside heW
    have hno (i : Bool) : G.vertex e i ∉ Z := by
      have ho : i = G.outsideEnd W e ∨ i = !(G.outsideEnd W e) := by
        cases i <;> cases G.outsideEnd W e <;> simp
      rcases ho with rfl|rfl
      · intro h
        apply hz_not_v
        exact hAt ▸ h
      · exact fun h => Finset.disjoint_left.mp hWZ hIn h
    exact (Finset.mem_filter.mp heZ).2
      (propext ⟨fun h => (hno false h).elim,fun h => (hno true h).elim⟩)
  have hOne (S : Finset V) (hn : v ∉ S)
      (hO : ∀ e ∈ G.borderSupport A S, G.outsideVertex S e = v) :
      G.supportDegree (G.borderSupport A S) v = (G.borderSupport A S).card := by
    unfold supportDegree
    calc
      _ = ∑ e ∈ G.borderSupport A S, 1 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hA := hO e he
        have hI := G.outsideEnd_other_inside he
        cases hb : G.outsideEnd S e
        · have h₀ : G.vertex e false = v := by simpa [outsideVertex,hb] using hA
          have h₁ : G.vertex e true ≠ v := fun h => hn (h ▸ (by simpa [hb] using hI))
          simp [incidenceDegree,h₀,h₁]
        · have h₁ : G.vertex e true = v := by simpa [outsideVertex,hb] using hA
          have h₀ : G.vertex e false ≠ v := fun h => hn (h ▸ (by simpa [hb] using hI))
          simp [incidenceDegree,h₀,h₁]
      _ = _ := by simp
  have hSub : G.borderSupport A W ∪ G.borderSupport A Z ⊆ A :=
    Finset.union_subset (G.borderSupport_subset A W) (G.borderSupport_subset A Z)
  have h3 := G.supportDegree_mono hSub v
  rw [G.supportDegree_union _ _ hDisj, hOne W hw_not_v hOuterW, hOne Z hz_not_v hOuterZ] at h3
  have hmax := bad.shrubbery.subcubic v
  rw [← G.supportDegree_eq_subgraphDegree] at hmax
  omega

end MinimalBadWatering
end Flow8.SignedGraph
