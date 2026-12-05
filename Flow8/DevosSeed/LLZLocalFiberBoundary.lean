import Flow8.DevosSeed.LLZLocalK2

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false

variable {V E W : Type*} {G : SignedGraph V E}

theorem FiberArm.other_owner_ne {R : Finset E} {owner : V → W}
    {x : W} {z : V} (a : FiberArm G (R := R) owner x z) :
    owner (G.vertex a.edge.val (!a.bit)) ≠ x := by
  intro h
  exact a.avoids (Eq.mp (congrArg (fun w : W => w ∈ a.tail.vertices) h) a.tail.start_mem_vertices)

namespace PartialPairMinor.LastExteriorArms

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T} {d : Bool} (D : M.LastExteriorArms d)

def fiberShore : Finset V := Finset.univ.filter (fun v => M.owner v = D.oldOwner)

@[simp] theorem mem_fiberShore (v : V) : v ∈ D.fiberShore ↔ M.owner v = D.oldOwner := by
  simp [fiberShore]

/-- Every retained incidence at the marked cubic vertex is exterior:
none of the three arms is a retained loop in this fibre. -/
theorem other_owner_ne_of_retained_incidence (h₃ : M.H.degree D.oldOwner = 3)
    (e : ↥M.retained) (b : Bool) (h : M.owner (G.vertex e.val b) = D.oldOwner) :
    M.owner (G.vertex e.val (!b)) ≠ D.oldOwner := by
  have hm : (e,b) ∈ Finset.univ.filter
      (fun a : Incidence (↥M.retained) => M.H.atVertex a = D.oldOwner) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  rw [D.incidence_exhaustion h₃] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have use {j : V} (a : FiberArm G (R := M.retained) M.owner D.oldOwner j)
      (h : (e,b) = (a.edge,a.bit)) :
      M.owner (G.vertex e.val (!b)) ≠ D.oldOwner := by
    intro hh
    apply a.other_owner_ne
    exact (congrArg (fun i : Incidence (↥M.retained) => M.owner (G.vertex i.1.val (!i.2))) h).symm.trans hh
  rcases hm with h₁ | h₂ | h₃'
  · exact use D.toMate h₁
  · exact use D.toOldFalse h₂
  · exact use D.toOldTrue h₃'

theorem fiberEdges_eq_inside_fiberShore (h₃ : M.H.degree D.oldOwner = 3) :
    G.fiberEdges M.contraction D.oldOwner = G.edgesInside A D.fiberShore := by
  classical
  ext e
  simp only [G.mem_fiberEdges,G.mem_edgesInside,D.mem_fiberShore]
  constructor
  · rintro ⟨ha,hR,hf⟩
    exact ⟨ha,hf,(M.contraction.deletedInternal e ha hR).symm.trans hf⟩
  · rintro ⟨ha,hf,ht⟩
    refine ⟨ha,fun he => ?_,hf⟩
    exact D.other_owner_ne_of_retained_incidence h₃ ⟨e,he⟩ false hf ht

theorem boundaryOn_fiberShore_eq (h₃ : M.H.degree D.oldOwner = 3) :
    G.boundaryOn A D.fiberShore =
      {D.toMate.edge.val,D.toOldFalse.edge.val,D.toOldTrue.edge.val} := by
  classical
  ext e
  rw [G.mem_boundaryOn]
  simp only [D.mem_fiberShore,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨he,hc⟩
    have heR : e ∈ M.retained := by
      by_contra h
      have hh := M.contraction.deletedInternal e he h
      exact hc (by rw [hh])
    have exists_bit : ∃ b, M.owner (G.vertex e b) = D.oldOwner := by
      by_cases h : M.owner (G.vertex e false) = D.oldOwner
      · exact ⟨false,h⟩
      · by_cases h' : M.owner (G.vertex e true) = D.oldOwner
        · exact ⟨true,h'⟩
        · exact (hc (propext ⟨fun hh => (h hh).elim,fun hh => (h' hh).elim⟩)).elim
    obtain ⟨b,hb⟩ := exists_bit
    let f : ↥M.retained := ⟨e,heR⟩
    have hMem : (f,b) ∈ Finset.univ.filter
        (fun a : Incidence (↥M.retained) => M.H.atVertex a = D.oldOwner) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    rw [D.incidence_exhaustion h₃] at hMem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hMem
    exact hMem.imp (congrArg (fun a : Incidence (↥M.retained) => a.1.val))
      (fun h => h.imp (congrArg (fun a : Incidence (↥M.retained) => a.1.val))
        (congrArg (fun a : Incidence (↥M.retained) => a.1.val)))
  · have get {j : V} (a : FiberArm G (R := M.retained) M.owner D.oldOwner j) :
        a.edge.val ∈ A ∧
        (M.owner (G.vertex a.edge.val false) = D.oldOwner) ≠
          (M.owner (G.vertex a.edge.val true) = D.oldOwner) := by
      refine ⟨M.contraction.retained_subset a.edge.property,?_⟩
      intro h
      have hStart := a.starts
      have hEnd := a.other_owner_ne
      cases hb : a.bit
      · exact hEnd (by simp only [hb,Bool.not_false] at hStart ⊢; exact h ▸ hStart)
      · exact hEnd (by simp only [hb,Bool.not_true] at hStart ⊢; exact h.symm ▸ hStart)
    rintro (rfl | rfl | rfl)
    · exact get D.toMate
    · exact get D.toOldFalse
    · exact get D.toOldTrue

theorem boundary_card_fiberShore (h₃ : M.H.degree D.oldOwner = 3) :
    (G.boundaryOn A D.fiberShore).card = 3 := by
  classical
  rw [D.boundaryOn_fiberShore_eq h₃]
  have h₁ : D.toMate.edge.val ≠ D.toOldFalse.edge.val :=
    fun h => D.toMate.edge_ne_of_disjoint_tails D.toOldFalse D.mate_false_disjoint (Subtype.ext h)
  have h₂ : D.toMate.edge.val ≠ D.toOldTrue.edge.val :=
    fun h => D.toMate.edge_ne_of_disjoint_tails D.toOldTrue D.mate_true_disjoint (Subtype.ext h)
  have h₃ : D.toOldFalse.edge.val ≠ D.toOldTrue.edge.val :=
    fun h => D.toOldFalse.edge_ne_of_disjoint_tails D.toOldTrue D.false_true_disjoint (Subtype.ext h)
  simp [Finset.card_insert_of_notMem,h₁,h₂,h₃]

end PartialPairMinor.LastExteriorArms
end Flow8.DevosSeed.LinkageObstruction
