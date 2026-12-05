import Flow8.DevosSeed.ClaimNineThetaLift
import Flow8.DevosSeed.LLZCycle

/-! A connected bridgeless two-circuit certificate, and the elementary
circular interval fact used when the excluded vertex lies on the rim. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

structure AvoidingCircuitCertificate (A : Finset E) (z : V) where
  edges : Finset E
  verts : Finset V
  inner_edges : Finset E
  inner_verts : Finset V
  supported : edges ⊆ A
  inside : edges ⊆ G.edgesInside edges verts
  connected : G.ConnectedOn edges verts
  bridgeless : G.BridgelessOn edges
  proper : inner_edges ⊂ edges
  inner : inner_verts ⊆ verts
  circuit : G.CircuitOn inner_edges inner_verts
  unbalanced : ¬ G.BalancedOn inner_edges
  avoids : z ∉ verts

theorem exists_avoidingCircuitCertificate_of_two_circuits
    {A C D : Finset E} {X Y : Finset V} {z r : V}
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hrX : r ∈ X) (hrY : r ∈ Y)
    (hn : ¬ G.BalancedOn C)
    (hNot : ∃ e ∈ D, e ∉ C)
    (hzX : z ∉ X) (hzY : z ∉ Y) :
    Nonempty (G.AvoidingCircuitCertificate A z) := by
  let B := C ∪ D
  let W := X ∪ Y
  have hCB : C ⊆ B := Finset.subset_union_left
  have hDB : D ⊆ B := Finset.subset_union_right
  have hXW : X ⊆ W := Finset.subset_union_left
  have hYW : Y ⊆ W := Finset.subset_union_right
  have hIn : B ⊆ G.edgesInside B W := by
    intro e he
    refine G.mem_edgesInside.mpr ⟨he,?_⟩
    rcases Finset.mem_union.mp he with h | h
    · exact ⟨hXW (G.mem_edgesInside.mp (hC.inside h)).2.1,
        hXW (G.mem_edgesInside.mp (hC.inside h)).2.2⟩
    · exact ⟨hYW (G.mem_edgesInside.mp (hD.inside h)).2.1,
        hYW (G.mem_edgesInside.mp (hD.inside h)).2.2⟩
  have hR (v : V) (hv : v ∈ W) : (G.underlyingOn (↑B : Set E)).Reachable r v := by
    rcases Finset.mem_union.mp hv with h | h
    · exact (G.reachable_of_connectedOn hC.connected hrX h).mono' (G.underlyingOn_mono_finite hCB)
    · exact (G.reachable_of_connectedOn hD.connected hrY h).mono' (G.underlyingOn_mono_finite hDB)
  have hConn := G.connectedOn_of_reachable_inside ⟨r,hXW hrX⟩ hIn
    (fun u hu v hv => (hR u hu).symm.trans (hR v hv))
  have hBr : G.BridgelessOn B := by
    intro f hf
    rcases Finset.mem_union.mp hf with h | h
    · exact ((G.bridgelessOn_of_evenOn (hC.even_degrees G)) f h).mono'
        (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ hCB))
    · exact ((G.bridgelessOn_of_evenOn (hD.even_degrees G)) f h).mono'
        (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ hDB))
  have hP : C ⊂ B := by
    obtain ⟨e,he,heC⟩ := hNot
    exact (Finset.ssubset_iff_of_subset hCB).mpr ⟨e,hDB he,heC⟩
  exact ⟨⟨B,W,C,X,Finset.union_subset hCA hDA,hIn,hConn,hBr,hP,hXW,hC,hn,
    fun hz => (Finset.mem_union.mp hz).elim hzX hzY⟩⟩

end Flow8.SignedGraph

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval

lemma arcVertex_start {n : ℕ} (a b : Fin n) : ArcVertexIndex a b a := by
  by_cases h : a = b
  · exact Or.inr h
  · apply Or.inl
    have hen : a.val ≠ b.val := fun he => h (Fin.ext he)
    unfold ArcEdgeIndex
    split_ifs <;> omega

lemma arcEdge_not_end {n : ℕ} (a b : Fin n) : ¬ ArcEdgeIndex a b b := by
  by_cases h : a.val ≤ b.val
  · simp [ArcEdgeIndex,h]
  · simp [ArcEdgeIndex,h]

lemma arcVertex_open_iff_of_not_ends {n : ℕ} {a b x : Fin n}
    (hab : a ≠ b) (hx₀ : x ≠ a) (hx₁ : x ≠ b) :
    ArcVertexIndex a b x ↔ InOpenCyclicArc a b x := by
  have h₀ : x.val ≠ a.val := fun h => hx₀ (Fin.ext h)
  have h₁ : x.val ≠ b.val := fun h => hx₁ (Fin.ext h)
  simp only [ArcVertexIndex,ArcEdgeIndex,InOpenCyclicArc,hx₁,or_false]
  rcases lt_or_gt_of_ne hab with h | h
  · have he : a.val < b.val := h
    rw [if_pos he.le,if_pos h]
    change (a.val ≤ x.val ∧ x.val < b.val) ↔ a.val < x.val ∧ x.val < b.val
    omega
  · have he : b.val < a.val := h
    rw [if_neg (not_le.mpr he),if_neg (not_lt_of_ge h.le)]
    change (a.val ≤ x.val ∨ x.val < b.val) ↔ a.val < x.val ∨ x.val < b.val
    omega

lemma arcVertex_reverse_iff_not {n : ℕ} {a b x : Fin n}
    (hab : a ≠ b) (hx₀ : x ≠ a) (hx₁ : x ≠ b) :
    ArcVertexIndex b a x ↔ ¬ ArcVertexIndex a b x := by
  have h₀ : x.val ≠ a.val := fun h => hx₀ (Fin.ext h)
  have h₁ : x.val ≠ b.val := fun h => hx₁ (Fin.ext h)
  simp only [ArcVertexIndex,ArcEdgeIndex,hx₀,hx₁,or_false]
  rcases lt_or_gt_of_ne hab with h | h
  · have he : a.val < b.val := h
    rw [if_neg (not_le.mpr he),if_pos he.le]
    omega
  · have he : b.val < a.val := h
    rw [if_pos he.le,if_neg (not_le.mpr he)]
    omega

/-- Interlaced endpoint pairs retain intersecting closed arcs whichever
orientation is chosen for each pair, provided endpoints are distinct. -/
lemma interlaced_arc_meet {n : ℕ} {a c b d : Fin n}
    (hac : a ≠ c) (hbd : b ≠ d) (hba : b ≠ a) (hbc : b ≠ c)
    (hda : d ≠ a) (hdc : d ≠ c)
    (hAlt : InOpenCyclicArc a c b ≠ InOpenCyclicArc a c d)
    {a' c' b' d' : Fin n}
    (hAC : (a' = a ∧ c' = c) ∨ (a' = c ∧ c' = a))
    (hBD : (b' = b ∧ d' = d) ∨ (b' = d ∧ d' = b)) :
    ∃ j, ArcVertexIndex a' c' j ∧ ArcVertexIndex b' d' j := by
  classical
  have hb : ArcVertexIndex b' d' b := by
    rcases hBD with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact arcVertex_start _ _
    · exact Or.inr rfl
  have hd : ArcVertexIndex b' d' d := by
    rcases hBD with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr rfl
    · exact arcVertex_start _ _
  have hNe : ArcVertexIndex a c b ≠ ArcVertexIndex a c d := fun h =>
    hAlt (propext ((arcVertex_open_iff_of_not_ends hac hba hbc).symm.trans
      ((Iff.of_eq h).trans (arcVertex_open_iff_of_not_ends hac hda hdc))))
  by_cases hB : ArcVertexIndex a c b
  · have hnD : ¬ ArcVertexIndex a c d := fun h => hNe (propext ⟨fun _ => h,fun _ => hB⟩)
    rcases hAC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨b,hB,hb⟩
    · exact ⟨d,(arcVertex_reverse_iff_not hac hda hdc).mpr hnD,hd⟩
  · have hD : ArcVertexIndex a c d := by
      by_contra h
      exact hNe (propext ⟨fun a => (hB a).elim,fun a => (h a).elim⟩)
    rcases hAC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨d,hD,hd⟩
    · exact ⟨b,(arcVertex_reverse_iff_not hac hba hbc).mpr hB,hb⟩

end Flow8.DevosSeed.LinkageObstruction
