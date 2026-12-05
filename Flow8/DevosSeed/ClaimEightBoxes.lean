import Flow8.DevosSeed.ClaimEightSegment
import Flow8.DevosSeed.Claim4
import Flow8.DevosSeed.LinkageSubdivide

/-! Exact concrete crossing-edge bookkeeping for the five Watkins--Mesner
boxes in the single-negative core. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

structure K23On (B : Finset E) (X : Finset V) where
  box : V → Box
  link : Bool → Fin 3 → E
  bit : Bool → Fin 3 → Bool
  link_mem : ∀ i j, link i j ∈ B
  left_link : ∀ i j, box (G.vertex (link i j) (bit i j)) = .inl i
  right_link : ∀ i j, box (G.vertex (link i j) (!(bit i j))) = .inr j
  crossing : ∀ e ∈ B, box (G.vertex e false) ≠ box (G.vertex e true) → ∃ i j, e = link i j
  supported : ∀ e ∈ B, ∀ b, G.vertex e b ∈ X

namespace K23On

variable {G} {B : Finset E} {X : Finset V}

noncomputable def ofPartition (hEnds : ∀ e ∈ B, ∀ b, G.vertex e b ∈ X)
    {t : Fin 3 → ↥X} (P : K23Partition (G.selectedGraph B X hEnds) t) :
    G.K23On B X := by
  classical
  let K := G.selectedGraph B X hEnds
  let L (i : Bool) (j : Fin 3) := {e : ↥B //
    BoxLink i j (P.box (K.vertex e false)) (P.box (K.vertex e true))}
  have linked (i : Bool) (j : Fin 3) : ∃ a : L i j, ∀ d : L i j, d = a :=
    Nat.card_eq_one_iff_exists.mp (P.unique i j)
  let a (i : Bool) (j : Fin 3) : L i j := Classical.choose (linked i j)
  let owner (v : V) : Box := if h : v ∈ X then P.box ⟨v,h⟩ else .inl false
  let f (i : Bool) (j : Fin 3) := (a i j).val.val
  let b (i : Bool) (j : Fin 3) := if owner (G.vertex (f i j) false) = .inl i then false else true
  have hOwner (e : ↥B) (b : Bool) : owner (G.vertex e.val b) = P.box (K.vertex e b) := by
    simp [owner,hEnds e.val e.property b,K,selectedGraph]
  have hF (i : Bool) (j : Fin 3) :
      BoxLink i j (owner (G.vertex (f i j) false)) (owner (G.vertex (f i j) true)) := by
    simpa only [f,hOwner] using (a i j).property
  refine ⟨owner,f,b,fun i j => (a i j).val.property,?_,?_,?_,hEnds⟩
  · intro i j
    rcases hF i j with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · simp [b,h₀]
    · have hn : owner (G.vertex (f i j) false) ≠ .inl i := by rw [h₀]; simp
      simp [b,hn,h₁]
  · intro i j
    rcases hF i j with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · simp [b,h₀,h₁]
    · have hn : owner (G.vertex (f i j) false) ≠ .inl i := by rw [h₀]; simp
      simp [b,h₀]
  · intro e he hn
    let d : ↥B := ⟨e,he⟩
    have hn' : P.box (K.vertex d false) ≠ P.box (K.vertex d true) := by
      rw [← hOwner,← hOwner]
      exact hn
    obtain ⟨i,j,h⟩ := P.noOther d hn'
    have hq := Classical.choose_spec (linked i j) (⟨d,h⟩ : L i j)
    exact ⟨i,j, congrArg (fun D : L i j => D.val.val) hq⟩

theorem ofPartition_terminal (hEnds : ∀ e ∈ B, ∀ b, G.vertex e b ∈ X)
    {t : Fin 3 → ↥X} (P : K23Partition (G.selectedGraph B X hEnds) t) (j : Fin 3) :
    (ofPartition hEnds P).box (t j).val = .inr j := by
  classical
  simpa [ofPartition] using P.terminal j

def shore (H : G.K23On B X) (a : Box) : Finset V := X.filter fun v => H.box v = a

@[simp] theorem mem_shore (H : G.K23On B X) {v : V} {a : Box} :
    v ∈ H.shore a ↔ v ∈ X ∧ H.box v = a := by simp [shore]

theorem disjoint_shores (H : G.K23On B X) {a b : Box} (hne : a ≠ b) :
    Disjoint (H.shore a) (H.shore b) :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    hne (((H.mem_shore.mp ha).2).symm.trans (H.mem_shore.mp hb).2)

def leftPort (H : G.K23On B X) (i : Bool) (j : Fin 3) : V :=
  G.vertex (H.link i j) (H.bit i j)

def rightPort (H : G.K23On B X) (i : Bool) (j : Fin 3) : V :=
  G.vertex (H.link i j) (!(H.bit i j))

theorem leftPort_mem (H : G.K23On B X) (i : Bool) (j : Fin 3) :
    H.leftPort i j ∈ H.shore (.inl i) :=
  H.mem_shore.mpr ⟨H.supported _ (H.link_mem i j) _,H.left_link i j⟩

theorem rightPort_mem (H : G.K23On B X) (i : Bool) (j : Fin 3) :
    H.rightPort i j ∈ H.shore (.inr j) :=
  H.mem_shore.mpr ⟨H.supported _ (H.link_mem i j) _,H.right_link i j⟩

theorem link_injective (H : G.K23On B X) {i i' : Bool} {j j' : Fin 3}
    (he : H.link i j = H.link i' j') : i = i' ∧ j = j' := by
  have hBits : H.bit i j = H.bit i' j' ∨ H.bit i j = !(H.bit i' j') := by
    cases H.bit i j <;> cases H.bit i' j' <;> decide
  have hL := H.left_link i j
  have hR := H.right_link i j
  rw [he] at hL hR
  rcases hBits with h | h
  · rw [h,H.left_link] at hL
    rw [h,H.right_link] at hR
    exact ⟨(Sum.inl.inj hL).symm,(Sum.inr.inj hR).symm⟩
  · rw [h,H.right_link] at hL
    cases hL

theorem mem_boundary_link_iff (H : G.K23On B X) (i : Bool) (j : Fin 3) (a : Box) :
    H.link i j ∈ G.boundaryOn B (H.shore a) ↔ a = .inl i ∨ a = .inr j := by
  have hL := H.left_link i j
  have hR := H.right_link i j
  have hBL := H.supported _ (H.link_mem i j) (H.bit i j)
  have hBR := H.supported _ (H.link_mem i j) (!(H.bit i j))
  simp only [G.mem_boundaryOn,H.mem_shore,H.link_mem,true_and]
  cases hb : H.bit i j
  · simp only [hb,Bool.not_false] at hL hR hBL hBR
    simp only [hL,hR,hBL,hBR,true_and]
    rw [show ((.inl i : Box) = a) ↔ a = .inl i from eq_comm,
      show ((.inr j : Box) = a) ↔ a = .inr j from eq_comm]
    by_cases hl : a = .inl i <;> by_cases hr : a = .inr j <;> simp [hl,hr]
  · simp only [hb,Bool.not_true] at hL hR hBL hBR
    simp only [hL,hR,hBL,hBR,true_and]
    rw [show ((.inl i : Box) = a) ↔ a = .inl i from eq_comm,
      show ((.inr j : Box) = a) ↔ a = .inr j from eq_comm]
    by_cases hl : a = .inl i <;> by_cases hr : a = .inr j <;> simp [hl,hr]

theorem boundary_left (H : G.K23On B X) (i : Bool) :
    G.boundaryOn B (H.shore (.inl i)) = Finset.univ.image (H.link i) := by
  ext e
  constructor
  · intro he
    have hE := G.mem_boundaryOn.mp he
    have hN : H.box (G.vertex e false) ≠ H.box (G.vertex e true) := by
      intro hn
      apply hE.2
      apply propext
      simp only [H.mem_shore,H.supported _ hE.1,true_and,hn]
    obtain ⟨i',j,rfl⟩ := H.crossing e hE.1 hN
    have hI := (H.mem_boundary_link_iff i' j (.inl i)).mp he
    simp only [Sum.inl.injEq,reduceCtorEq,or_false] at hI
    subst i'
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · intro he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact (H.mem_boundary_link_iff i j _).mpr (Or.inl rfl)

theorem boundary_right (H : G.K23On B X) (j : Fin 3) :
    G.boundaryOn B (H.shore (.inr j)) = Finset.univ.image (fun i => H.link i j) := by
  ext e
  constructor
  · intro he
    have hE := G.mem_boundaryOn.mp he
    have hN : H.box (G.vertex e false) ≠ H.box (G.vertex e true) := by
      intro hn
      apply hE.2
      apply propext
      simp only [H.mem_shore,H.supported _ hE.1,true_and,hn]
    obtain ⟨i,j',rfl⟩ := H.crossing e hE.1 hN
    have hJ := (H.mem_boundary_link_iff i j' (.inr j)).mp he
    simp only [Sum.inr.injEq,reduceCtorEq,false_or] at hJ
    subst j'
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact (H.mem_boundary_link_iff i j _).mpr (Or.inr rfl)

theorem card_boundary_left (H : G.K23On B X) (i : Bool) :
    (G.boundaryOn B (H.shore (.inl i))).card = 3 := by
  rw [H.boundary_left,Finset.card_image_of_injective _ (fun _ _ h => (H.link_injective h).2)]
  decide

theorem card_boundary_right (H : G.K23On B X) (j : Fin 3) :
    (G.boundaryOn B (H.shore (.inr j))).card = 2 := by
  rw [H.boundary_right,Finset.card_image_of_injective _ (fun _ _ h => (H.link_injective h).1)]
  decide

theorem shore_nonempty (H : G.K23On B X) (a : Box) : (H.shore a).Nonempty := by
  cases a with
  | inl i => exact ⟨_,H.leftPort_mem i 0⟩
  | inr j => exact ⟨_,H.rightPort_mem false j⟩

theorem shore_ssubset (H : G.K23On B X) (a : Box) : H.shore a ⊂ X := by
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
  cases a with
  | inl i =>
    have hp := H.mem_shore.mp (H.rightPort_mem false 0)
    exact ⟨_,hp.1,fun h => by have hh := hp.2.symm.trans (H.mem_shore.mp h).2; cases hh⟩
  | inr j =>
    have hp := H.mem_shore.mp (H.leftPort_mem false 0)
    exact ⟨_,hp.1,fun h => by have hh := hp.2.symm.trans (H.mem_shore.mp h).2; cases hh⟩

theorem connected_shore (H : G.K23On B X)
    (hConn : G.ConnectedOn B X) (hBr : G.BridgelessOn B) (a : Box) :
    G.ConnectedOn (G.edgesInside B (H.shore a)) (H.shore a) :=
  G.connectedOn_inside_of_small_boundary hConn hBr (H.shore_nonempty a) (H.shore_ssubset a)
    (by cases a with
        | inl i => rw [H.card_boundary_left]
        | inr j => rw [H.card_boundary_right]; decide)

end K23On

end Flow8.SignedGraph
