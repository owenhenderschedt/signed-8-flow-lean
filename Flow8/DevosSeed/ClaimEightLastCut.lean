import Flow8.DevosSeed.ClaimEightHull

/-! Boundary bookkeeping on the last left box of Claim 8. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

namespace K23On

variable {G} {B : Finset E} {X : Finset V}

theorem cross_left (H : G.K23On B X) (i : Bool) (j : Fin 3) :
    G.CrossIncidence B (H.shore (.inl i)) (H.link i j) (H.bit i j) :=
  ⟨H.link_mem i j,H.leftPort_mem i j,
    fun h => Finset.disjoint_left.mp (H.disjoint_shores (by simp)) h (H.rightPort_mem i j)⟩

theorem boundary_subleft_of_single_internal (H : G.K23On B X) (i : Bool)
    {U : Finset V} (hU : U ⊆ H.shore (.inl i)) {f : E}
    (hf : G.boundaryOn (G.edgesInside B (H.shore (.inl i))) U = {f}) (g : E) :
    g ∈ G.boundaryOn B U ↔
      g = f ∨ ∃ j : Fin 3, g = H.link i j ∧ H.leftPort i j ∈ U := by
  constructor
  · intro hg
    obtain ⟨b,hgb⟩ := G.exists_crossIncidence hg
    have hL := hU hgb.2.1
    by_cases hR : G.vertex g (!b) ∈ H.shore (.inl i)
    · have hgI : g ∈ G.edgesInside B (H.shore (.inl i)) := G.mem_edgesInside.mpr
        ⟨hgb.1,by cases b <;> first | exact ⟨hL,hR⟩ | exact ⟨hR,hL⟩⟩
      have hi : G.CrossIncidence (G.edgesInside B (H.shore (.inl i))) U g b := ⟨hgI,hgb.2⟩
      have hh := hi.mem_boundaryOn G
      rw [hf] at hh
      exact Or.inl (Finset.mem_singleton.mp hh)
    · have hc : G.CrossIncidence B (H.shore (.inl i)) g b := ⟨hgb.1,hL,hR⟩
      have hm := hc.mem_boundaryOn G
      rw [H.boundary_left] at hm
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
      have hBit := hc.bit_unique G (H.cross_left i j)
      have hIn := hgb.2.1
      rw [hBit] at hIn
      exact Or.inr ⟨j,rfl,hIn⟩
  · rintro (rfl | ⟨j,rfl,hh⟩)
    · apply G.boundaryOn_mono (show G.edgesInside B (H.shore (.inl i)) ⊆ B from Finset.filter_subset _ _) U
      rw [hf]
      exact Finset.mem_singleton_self _
    · exact (show G.CrossIncidence B U (H.link i j) (H.bit i j) from
        ⟨H.link_mem i j,hh,fun hz => (H.cross_left i j).2.2 (hU hz)⟩).mem_boundaryOn G

theorem internal_boundary_sdiff (B : Finset E) {L U : Finset V} :
    G.boundaryOn (G.edgesInside B L) (L \ U) = G.boundaryOn (G.edgesInside B L) U := by
  classical
  ext f
  simp only [G.mem_boundaryOn,G.mem_edgesInside]
  constructor <;> rintro ⟨h,hn⟩ <;> refine ⟨h,?_⟩ <;>
    simp only [Finset.mem_sdiff,h.2.1,h.2.2,true_and] at *
  all_goals
    by_cases h₀ : G.vertex f false ∈ U <;> by_cases h₁ : G.vertex f true ∈ U <;>
      simp [h₀,h₁] at hn ⊢

theorem cut_partition_last_left (H : G.K23On B X) (hBr : G.BridgelessOn B)
    {U : Finset V} (hU : U ⊆ H.shore (.inl false))
    (h₁ : H.leftPort false 1 ∉ U) (h₂ : H.leftPort false 2 ∉ U) {f : E}
    (hf : G.boundaryOn (G.edgesInside B (H.shore (.inl false))) U = {f}) :
    H.leftPort false 0 ∈ U ∧
    G.boundaryOn B U = {H.link false 0,f} ∧
    G.boundaryOn B (H.shore (.inl false) \ U) = {f,H.link false 1,H.link false 2} := by
  let L := H.shore (.inl false)
  let Z := L \ U
  have hCutU (g : E) : g ∈ G.boundaryOn B U ↔ g = f ∨
      ∃ j : Fin 3, g = H.link false j ∧ H.leftPort false j ∈ U :=
    H.boundary_subleft_of_single_internal false hU hf g
  have hZero : H.leftPort false 0 ∈ U := by
    by_contra h0
    have hBad : G.boundaryOn B U = {f} := by
      ext g
      rw [hCutU,Finset.mem_singleton]
      constructor
      · rintro (h | ⟨j,rfl,h⟩)
        · exact h
        · fin_cases j
          · exact (h0 h).elim
          · exact (h₁ h).elim
          · exact (h₂ h).elim
      · exact Or.inl
    exact (G.boundaryOn_card_ne_one_of_bridgeless hBr U) (by simp [hBad])
  refine ⟨hZero,?_,?_⟩
  · ext g
    rw [hCutU,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (h | ⟨j,rfl,h⟩)
      · exact Or.inr h
      · fin_cases j
        · exact Or.inl rfl
        · exact (h₁ h).elim
        · exact (h₂ h).elim
    · rintro (rfl | h)
      · exact Or.inr ⟨0,rfl,hZero⟩
      · exact Or.inl h
  · have hBZ : G.boundaryOn (G.edgesInside B L) Z = {f} :=
      (internal_boundary_sdiff (G := G) B).trans hf
    change G.boundaryOn B Z = _
    ext g
    rw [H.boundary_subleft_of_single_internal false (show Z ⊆ L from Finset.sdiff_subset) hBZ,
      Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (h | ⟨j,rfl,h⟩)
      · exact Or.inl h
      · fin_cases j
        · exact ((Finset.mem_sdiff.mp h).2 hZero).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨1,h,Finset.mem_sdiff.mpr ⟨H.leftPort_mem false 1,h₁⟩⟩
      · exact Or.inr ⟨2,h,Finset.mem_sdiff.mpr ⟨H.leftPort_mem false 2,h₂⟩⟩

def flipBox : Box → Box
  | .inl i => .inl (!i)
  | .inr j => .inr j

theorem flipBox_involutive : Function.Involutive flipBox := by
  intro a
  cases a <;> simp [flipBox]

def flip (H : G.K23On B X) : G.K23On B X where
  box := flipBox ∘ H.box
  link i := H.link (!i)
  bit i := H.bit (!i)
  link_mem i := H.link_mem (!i)
  left_link i j := by simp [H.left_link,flipBox]
  right_link i j := by simp [H.right_link,flipBox]
  crossing e he hn := by
    obtain ⟨i,j,h⟩ := H.crossing e he (fun heq => hn (congrArg flipBox heq))
    exact ⟨!i,j,by simpa using h⟩
  supported := H.supported

theorem flip_left_shore (H : G.K23On B X) (i : Bool) :
    H.flip.shore (.inl i) = H.shore (.inl (!i)) := by
  ext v
  rw [H.flip.mem_shore,H.mem_shore]
  change (v ∈ X ∧ flipBox (H.box v) = .inl i) ↔ _
  cases h : H.box v
  · rename_i a
    cases a <;> cases i <;> simp [flipBox]
  · simp [flipBox]

theorem flip_right_shore (H : G.K23On B X) (j : Fin 3) :
    H.flip.shore (.inr j) = H.shore (.inr j) := by
  ext v
  rw [H.flip.mem_shore,H.mem_shore]
  change (v ∈ X ∧ flipBox (H.box v) = .inr j) ↔ _
  cases h : H.box v <;> simp [flipBox]

end K23On

namespace SingleNegativeChart

variable {G} {A : Finset E} {e : E} {W X : Finset V}

noncomputable def flip (M : G.SingleNegativeChart A e W X) : G.SingleNegativeChart A e W X where
  board := M.board.flip
  marks_mem j := (M.board.flip_right_shore j).symm ▸ M.marks_mem j
  core := M.core
  bad := M.bad
  bridges := M.bridges
  loopless := M.loopless
  negative_mem := M.negative_mem
  negative := M.negative
  positive_other := M.positive_other
  two_connected := M.two_connected
  first := M.first
  first_mem := M.first_mem
  mark := M.mark
  first_ne := M.first_ne
  ports := M.ports
  second_degree := M.second_degree
  degree_two := M.degree_two
  no_cubic_with_theta_outside := M.no_cubic_with_theta_outside

end SingleNegativeChart

end Flow8.SignedGraph
