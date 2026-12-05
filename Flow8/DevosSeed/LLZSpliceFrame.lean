import Flow8.DevosSeed.LLZSpliceGraph
import Flow8.DevosSeed.LLZSpliceOrder

/-! The concrete circular frame after replacing an old perimeter vertex
by a local perimeter arc. The two named hinge equations are the
only interfaces needed for the indexed edges around the new perimeter. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

variable {W J U L : Type*} [DecidableEq W]
variable {H : SignedGraph W J} {F : SignedGraph U L}
variable {k q : ℕ} {T : PairTerminals W k} {S : PairTerminals U q}
variable (B : OrderedBoundary H T) (C : OrderedBoundary F S)

namespace OrderedBoundary

/-- The old origin before replacing it by the local prefix. -/
def origin (h : 0 < B.length) : Fin B.length := ⟨0,h⟩

variable {B C}

/-- After the prefix, new indices refer to old indices shifted by
the length of the inserted arc. -/
def oldSpliceIndex {n l : ℕ} (b : Fin l) (i : Fin (b.val + n)) (hi : b.val ≤ i.val) :
    Fin n :=
  ⟨i.val - b.val,by have hLt := i.isLt; omega⟩

def localSpliceIndex {n l : ℕ} (b : Fin l) (i : Fin (b.val + n))
    (hi : i.val ≤ b.val) : Fin l :=
  ⟨i.val,lt_of_le_of_lt hi b.isLt⟩

variable (B C)

/-- Boundary vertices in the inserted arc are local. All other old
boundary positions survive, except for the replaced origin. -/
def spliceVertexAt (hB : 0 < B.length) (b : Fin C.length) (i : Fin (b.val + B.length)) :
    RefinedVertices (B.vertexAt (B.origin hB)) U :=
  if h : i.val ≤ b.val then .inr (C.vertexAt (localSpliceIndex b i h))
  else .inl ⟨B.vertexAt (oldSpliceIndex b i (by omega)),fun eq => by
    have hE := B.vertexDistinct eq
    have hv := congrArg Fin.val hE
    change i.val - b.val = 0 at hv
    omega⟩

/-- All old perimeter edges survive; strictly before the last local
prefix index, the new perimeter uses the local prefix edges. -/
def spliceEdgeAt (b : Fin C.length) (i : Fin (b.val + B.length)) : J ⊕ L :=
  if h : i.val < b.val then .inr (C.edgeAt (localSpliceIndex b i h.le))
  else .inl (B.edgeAt (oldSpliceIndex b i (by omega)))

theorem spliceVertexAt_injective (hB : 0 < B.length) (b : Fin C.length) :
    Function.Injective (B.spliceVertexAt C hB b) := by
  intro i j he
  by_cases hi : i.val ≤ b.val <;> by_cases hj : j.val ≤ b.val
  · rw [spliceVertexAt,dif_pos hi,spliceVertexAt,dif_pos hj] at he
    exact Fin.ext (congrArg (fun x : Fin C.length => x.val) (C.vertexDistinct (Sum.inr.inj he)))
  · rw [spliceVertexAt,dif_pos hi,spliceVertexAt,dif_neg hj] at he
    cases he
  · rw [spliceVertexAt,dif_neg hi,spliceVertexAt,dif_pos hj] at he
    cases he
  · rw [spliceVertexAt,dif_neg hi,spliceVertexAt,dif_neg hj] at he
    have h := congrArg Fin.val (B.vertexDistinct (congrArg Subtype.val (Sum.inl.inj he)))
    change i.val - b.val = j.val - b.val at h
    exact Fin.ext (by omega)

theorem spliceEdgeAt_injective (b : Fin C.length) :
    Function.Injective (B.spliceEdgeAt C b) := by
  intro i j he
  by_cases hi : i.val < b.val <;> by_cases hj : j.val < b.val
  · rw [spliceEdgeAt,dif_pos hi,spliceEdgeAt,dif_pos hj] at he
    exact Fin.ext (congrArg (fun x : Fin C.length => x.val) (C.edgeDistinct (Sum.inr.inj he)))
  · rw [spliceEdgeAt,dif_pos hi,spliceEdgeAt,dif_neg hj] at he
    cases he
  · rw [spliceEdgeAt,dif_neg hi,spliceEdgeAt,dif_pos hj] at he
    cases he
  · rw [spliceEdgeAt,dif_neg hi,spliceEdgeAt,dif_neg hj] at he
    have h := congrArg Fin.val (B.edgeDistinct (Sum.inl.inj he))
    change i.val - b.val = j.val - b.val at h
    exact Fin.ext (by omega)

/-- The translated index of each old boundary edge. -/
def oldSplicePos {l : ℕ} (b : Fin l) (j : Fin B.length) : Fin (b.val + B.length) :=
  ⟨b.val + j.val,Nat.add_lt_add_left j.isLt b.val⟩

theorem spliceEdgeAt_old (b : Fin C.length) (j : Fin B.length) :
    B.spliceEdgeAt C b (B.oldSplicePos b j) = .inl (B.edgeAt j) := by
  have h : ¬ (B.oldSplicePos b j).val < b.val := by change ¬ b.val + j.val < b.val; omega
  have hJ : oldSpliceIndex b (B.oldSplicePos b j) (by change b.val ≤ b.val+j.val; omega) = j := by
    apply Fin.ext
    change b.val + j.val - b.val = j.val
    omega
  rw [spliceEdgeAt,dif_neg h,hJ]

theorem spliceVertexAt_old (hB : 0 < B.length) (b : Fin C.length) (j : Fin B.length)
    (hj : j ≠ B.origin hB) :
    B.spliceVertexAt C hB b (B.oldSplicePos b j) =
      .inl ⟨B.vertexAt j,fun he => hj (B.vertexDistinct he)⟩ := by
  have hNZ : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
  have h : ¬ (B.oldSplicePos b j).val ≤ b.val := by
    change ¬ b.val + j.val ≤ b.val
    omega
  have hJ : oldSpliceIndex b (B.oldSplicePos b j) (by change b.val ≤ b.val+j.val; omega) = j := by
    apply Fin.ext
    change b.val + j.val - b.val = j.val
    omega
  rw [spliceVertexAt,dif_neg h]
  exact congrArg Sum.inl (Subtype.ext (congrArg B.vertexAt hJ))

def localSplicePos {l : ℕ} (hB : 0 < B.length) (b : Fin l) (j : Fin l)
    (hj : j ≤ b) : Fin (b.val + B.length) :=
  ⟨j.val,by
    change j.val < b.val + B.length
    have hj' : j.val ≤ b.val := hj
    omega⟩

theorem spliceVertexAt_local (hB : 0 < B.length) (b j : Fin C.length) (hj : j ≤ b) :
    B.spliceVertexAt C hB b (B.localSplicePos hB b j hj) = .inr (C.vertexAt j) := by
  rw [spliceVertexAt,dif_pos (show (B.localSplicePos hB b j hj).val ≤ b.val from hj)]
  rfl

theorem spliceEdgeAt_local (hB : 0 < B.length) (b j : Fin C.length) (hj : j < b) :
    B.spliceEdgeAt C b (B.localSplicePos hB b j hj.le) = .inr (C.edgeAt j) := by
  rw [spliceEdgeAt,dif_pos (show (B.localSplicePos hB b j hj.le).val < b.val from hj)]
  rfl

/-- The new frame follows concrete edges, including across both seams. -/
theorem splice_step (hB : 2 ≤ B.length) (hC : 0 < C.length) (b : Fin C.length)
    (hinge : ∀ (e : J) (s : Bool), H.vertex e s = B.vertexAt (B.origin (by omega)) → U)
    (exitHinge : ∀ (s : Bool)
      (hs : H.vertex (B.edgeAt (B.origin (by omega))) s = B.vertexAt (B.origin (by omega))),
      hinge (B.edgeAt (B.origin (by omega))) s hs = C.vertexAt b)
    (entryHinge : ∀ (s : Bool)
      (hs : H.vertex (B.edgeAt (prev (B.origin (by omega)))) s = B.vertexAt (B.origin (by omega))),
      hinge (B.edgeAt (prev (B.origin (by omega)))) s hs = C.vertexAt (C.origin hC)) :
    ∀ i, ∃ s : Bool,
      (H.spliceVertex F _ hinge).vertex (B.spliceEdgeAt C b i) s =
        B.spliceVertexAt C (by omega) b i ∧
      (H.spliceVertex F _ hinge).vertex (B.spliceEdgeAt C b i) (!s) =
        B.spliceVertexAt C (by omega) b (next i) := by
  intro i
  let hB₀ : 0 < B.length := by omega
  let z := B.origin hB₀
  let x := B.vertexAt z
  let hK := H.spliceVertex F x hinge
  have hi := i.isLt
  change i.val < b.val + B.length at hi
  have hNextVal : (next i).val =
      if i.val + 1 = b.val + B.length then 0 else i.val + 1 := rfl
  by_cases hI : i.val < b.val
  · let j := localSpliceIndex b i hI.le
    have hJ : j < b := hI
    have heq : B.localSplicePos hB₀ b j hJ.le = i := Fin.ext rfl
    have hjN : next j ≤ b := by
      have hNe : j.val + 1 ≠ C.length := fun hh => by
        have hd := b.isLt
        have hj := hJ
        omega
      have hV : (next j).val = j.val + 1 := by simp [next,hNe]
      change (next j).val ≤ b.val
      omega
    have hNext : B.localSplicePos hB₀ b (next j) hjN = next i := by
      apply Fin.ext
      change (next j).val = (next i).val
      have hNe : j.val + 1 ≠ C.length := by have := b.isLt; show j.val + 1 ≠ C.length; omega
      have hNum : ¬ i.val + 1 = b.val + B.length := by omega
      rw [hNextVal,if_neg hNum]
      have hV : (next j).val = j.val + 1 := by simp [next,hNe]
      exact hV
    obtain ⟨s,hs,ht⟩ := C.step j
    refine ⟨s,?_⟩
    have he := B.spliceEdgeAt_local C hB₀ b j hJ
    have hs' := B.spliceVertexAt_local C hB₀ b j hJ.le
    have ht' := B.spliceVertexAt_local C hB₀ b (next j) hjN
    rw [heq] at he hs'
    rw [hNext] at ht'
    rw [he,hs',ht']
    exact ⟨congrArg Sum.inr hs,congrArg Sum.inr ht⟩
  · let j := oldSpliceIndex b i (by omega)
    have heq : B.oldSplicePos b j = i := by
      apply Fin.ext
      change b.val + (i.val - b.val) = i.val
      omega
    obtain ⟨s,hs,ht⟩ := B.step j
    have hSpE : B.spliceEdgeAt C b i = .inl (B.edgeAt j) := by
      rw [← heq,B.spliceEdgeAt_old C]
    by_cases hJ : j = z
    · have hnz : next j ≠ z := by
        rw [hJ]
        exact next_ne_self_of_two hB _
      have hj0 : j.val = 0 := congrArg Fin.val hJ
      have hIeq : i.val = b.val := by
        change i.val - b.val = 0 at hj0
        omega
      have hRim : B.localSplicePos hB₀ b b le_rfl = i := Fin.ext hIeq.symm
      have hNext : B.oldSplicePos b (next j) = next i := by
        apply Fin.ext
        change b.val + (next j).val = (next i).val
        have hNe : ¬ i.val + 1 = b.val + B.length := by omega
        rw [hNextVal,if_neg hNe]
        have hN : j.val + 1 ≠ B.length := by omega
        have hV : (next j).val = j.val + 1 := by simp [next,hN]
        rw [hV,hj0,hIeq]
      refine ⟨s,?_⟩
      have hs' := B.spliceVertexAt_local C hB₀ b b le_rfl
      have ht' := B.spliceVertexAt_old C hB₀ b (next j) hnz
      rw [hRim] at hs'
      rw [hNext] at ht'
      rw [hSpE,hs',ht']
      have hsX : H.vertex (B.edgeAt j) s = x := hs.trans (congrArg B.vertexAt hJ)
      have htX : H.vertex (B.edgeAt j) (!s) ≠ x :=
        fun h => hnz (B.vertexDistinct (ht.symm.trans h))
      change H.spliceOldEnd x hinge (B.edgeAt j) s = _ ∧ H.spliceOldEnd x hinge (B.edgeAt j) (!s) = _
      rw [H.spliceOldEnd_inr hinge _ _ hsX,H.spliceOldEnd_inl hinge _ _ htX]
      refine ⟨?_,congrArg Sum.inl (Subtype.ext ht)⟩
      apply congrArg Sum.inr
      have hAux (j' : Fin B.length) (he : j' = z)
          (hs' : H.vertex (B.edgeAt j') s = x) : hinge (B.edgeAt j') s hs' = C.vertexAt b := by
        subst j'
        exact exitHinge s hs'
      exact hAux j hJ hsX
    · have hsX : H.vertex (B.edgeAt j) s ≠ x :=
        fun h => hJ (B.vertexDistinct (hs.symm.trans h))
      by_cases hAfter : next j = z
      · have hjLast : j = prev z := by
          have hP : next (prev z) = next j := (next_prev z).trans hAfter.symm
          apply Fin.ext
          have hz : z.val = 0 := rfl
          have hjN : j.val + 1 = B.length := by
            have hE := congrArg Fin.val hAfter
            by_contra hn
            simp [next,hn,hz] at hE
          simp [prev,hz]
          omega
        have hWrap : i.val + 1 = b.val + B.length := by
          have hz : z.val = 0 := rfl
          have hjV := congrArg Fin.val hjLast
          have hjN : (prev z).val = B.length - 1 := by simp [prev,hz]
          rw [hjN] at hjV
          change i.val - b.val = B.length - 1 at hjV
          omega
        have hNext : B.localSplicePos hB₀ b (C.origin hC) (Nat.zero_le _) = next i := by
          apply Fin.ext
          change 0 = (next i).val
          rw [hNextVal,if_pos hWrap]
        refine ⟨s,?_⟩
        have hs' := B.spliceVertexAt_old C hB₀ b j hJ
        have ht' := B.spliceVertexAt_local C hB₀ b (C.origin hC) (Nat.zero_le _)
        rw [heq] at hs'
        rw [hNext] at ht'
        rw [hSpE,hs',ht']
        have htEq : H.vertex (B.edgeAt j) (!s) = x := ht.trans (congrArg B.vertexAt hAfter)
        change H.spliceOldEnd x hinge (B.edgeAt j) s = _ ∧ H.spliceOldEnd x hinge (B.edgeAt j) (!s) = _
        rw [H.spliceOldEnd_inl hinge _ _ hsX,H.spliceOldEnd_inr hinge _ _ htEq]
        refine ⟨congrArg Sum.inl (Subtype.ext hs),?_⟩
        apply congrArg Sum.inr
        have hAux (j' : Fin B.length) (he : j' = prev z)
            (ht' : H.vertex (B.edgeAt j') (!s) = x) :
            hinge (B.edgeAt j') (!s) ht' = C.vertexAt (C.origin hC) := by
          subst j'
          exact entryHinge (!s) ht'
        exact hAux j hjLast htEq
      · have hNoWrap : i.val + 1 ≠ b.val + B.length := by
          intro hWrap
          apply hAfter
          apply Fin.ext
          have hWrapJ : j.val + 1 = B.length := by
            change (i.val - b.val) + 1 = B.length
            omega
          simp [next,hWrapJ,z,origin]
        have hNext : B.oldSplicePos b (next j) = next i := by
          apply Fin.ext
          change b.val + (next j).val = (next i).val
          have hNoWrapJ : j.val + 1 ≠ B.length := by
            intro hWrapJ
            apply hNoWrap
            change (i.val - b.val) + 1 = B.length at hWrapJ
            omega
          have hNot : (next j).val = j.val + 1 := by simp [next,hNoWrapJ]
          rw [hNextVal,if_neg hNoWrap,hNot]
          change b.val + (i.val - b.val + 1) = i.val + 1
          omega
        refine ⟨s,?_⟩
        have hs' := B.spliceVertexAt_old C hB₀ b j hJ
        have ht' := B.spliceVertexAt_old C hB₀ b (next j) hAfter
        rw [heq] at hs'
        rw [hNext] at ht'
        rw [hSpE,hs',ht']
        have htX : H.vertex (B.edgeAt j) (!s) ≠ x :=
          fun h => hAfter (B.vertexDistinct (ht.symm.trans h))
        change H.spliceOldEnd x hinge (B.edgeAt j) s = _ ∧ H.spliceOldEnd x hinge (B.edgeAt j) (!s) = _
        rw [H.spliceOldEnd_inl hinge _ _ hsX,H.spliceOldEnd_inl hinge _ _ htX]
        exact ⟨congrArg Sum.inl (Subtype.ext hs),congrArg Sum.inl (Subtype.ext ht)⟩

end OrderedBoundary
end Flow8.DevosSeed.LinkageObstruction
