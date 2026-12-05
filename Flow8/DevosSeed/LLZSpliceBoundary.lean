import Flow8.DevosSeed.LLZSpliceFrame
import Flow8.DevosSeed.LLZMergeDetours

/-! The perimeter produced by the graph splice has the required
noninterlacing detour partition. It can be used as an actual ordered
boundary in the multiple-pair induction. -/

namespace Flow8.DevosSeed.LinkageObstruction.OrderedBoundary

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open SimpleGraph

variable {W J U L : Type*} [DecidableEq W]
variable {H : SignedGraph W J} {F : SignedGraph U L}
variable {k q : ℕ} {T : PairTerminals W k} {S : PairTerminals U q}
variable (B : OrderedBoundary H T) (C : OrderedBoundary F S)

/-- On the outside the new perimeter uses all old perimeter edge IDs.
Inside it uses exactly the preserved prefix edge IDs. -/
theorem spliceDetourSet_eq (hB : 0 < B.length) (b : Fin C.length) :
    {e : J ⊕ L | ∀ i, B.spliceEdgeAt C b i ≠ e} =
      spliceAllowed B.fullDetourSet (C.prefixDetourSet b) := by
  ext e
  cases e with
  | inl e =>
    change (∀ i, B.spliceEdgeAt C b i ≠ .inl e) ↔ ∀ j, B.edgeAt j ≠ e
    constructor
    · intro he j h
      exact he (B.oldSplicePos b j) ((B.spliceEdgeAt_old C b j).trans (congrArg Sum.inl h))
    · intro he i hi
      by_cases h : i.val < b.val
      · rw [spliceEdgeAt,dif_pos h] at hi
        cases hi
      · rw [spliceEdgeAt,dif_neg h] at hi
        exact he _ (Sum.inl.inj hi)
  | inr e =>
    change (∀ i, B.spliceEdgeAt C b i ≠ .inr e) ↔ ∀ j, j < b → C.edgeAt j ≠ e
    constructor
    · intro he j hj h
      exact he (B.localSplicePos hB b j hj.le)
        ((B.spliceEdgeAt_local C hB b j hj).trans (congrArg Sum.inr h))
    · intro he i hi
      by_cases h : i.val < b.val
      · rw [spliceEdgeAt,dif_pos h] at hi
        exact he _ h (Sum.inr.inj hi)
      · rw [spliceEdgeAt,dif_neg h] at hi
        cases hi

/-- The exact detour partition on the spliced frame is noninterlacing
if every old nonperimeter edge at the replaced vertex attaches to the
complementary-arc component in the local graph. -/
theorem splice_nonInterlacing (hB : 0 < B.length) (b : Fin C.length) (hb : 0 < b.val)
    (hinge : ∀ (e : J) (s : Bool), H.vertex e s = B.vertexAt (B.origin hB) → U)
    (hHinge : ∀ e ∈ B.fullDetourSet, ∀ s (h : H.vertex e s = B.vertexAt (B.origin hB)),
      C.prefixDetourLabel b (hinge e s h) = none) :
    NonInterlacing (fun i =>
      ((H.spliceVertex F (B.vertexAt (B.origin hB)) hinge).underlyingOn
        {e | ∀ j, B.spliceEdgeAt C b j ≠ e}).connectedComponentMk
          (B.spliceVertexAt C hB b i)) := by
  classical
  let x := B.vertexAt (B.origin hB)
  let P := B.fullDetourSet
  let Q := C.prefixDetourSet b
  let f := C.prefixDetourLabel b
  let lab := H.spliceDetourLabel x P f
  let old := fun j => (H.underlyingOn P).connectedComponentMk (B.vertexAt j)
  let new := mergedPrefix
    (fun j => (F.underlyingOn C.fullDetourSet).connectedComponentMk (C.vertexAt j)) b
  have hMark : f (C.vertexAt b) = none :=
    C.prefixDetourLabel_eq_none_of_complement ⟨b,Or.inr le_rfl,rfl⟩
  have hExact := H.splice_detour_exact F x hinge f hMark
    (C.prefixDetourLabel_exact b hb) hHinge
  have hOld : NonInterlacing old := B.nonInterlacing
  have hNew : NonInterlacing new :=
    NonInterlacing.merge_complement C.nonInterlacing b
  have hNewLast : new ⟨b.val + 1 - 1,by omega⟩ = none := by
    have hE : (⟨b.val + 1 - 1,by omega⟩ : Fin (b.val + 1)) = Fin.last b.val :=
      Fin.ext (by change b.val + 1 - 1 = b.val; omega)
    rw [hE]
    exact mergedPrefix_last _ _
  have hOrder := NonInterlacing.splice_prefix hOld hNew hB
    (Nat.succ_pos b.val) hNewLast
  have hLen : b.val + B.length = (b.val + 1) + (B.length - 1) := by omega
  let g : Fin (b.val + B.length) → Fin ((b.val + 1) + (B.length - 1)) := Fin.cast hLen
  have hLT {v w : Fin (b.val + B.length)} (h : v < w) : g v < g w := h
  have hLab (i : Fin (b.val + B.length)) :
      lab (B.spliceVertexAt C hB b i) = spliceLabel old new hB (g i) := by
    by_cases hi : i.val ≤ b.val
    · rw [spliceVertexAt,dif_pos hi]
      have hG : (g i).val < b.val + 1 := Nat.lt_succ_of_le hi
      rw [spliceLabel,dif_pos hG]
      change (f (C.vertexAt (localSpliceIndex b i hi))).elim _ _ =
        (new ⟨(g i).val,hG⟩).elim _ _
      have hI : localSpliceIndex b i hi = prefixIndex b ⟨(g i).val,hG⟩ := Fin.ext rfl
      rw [hI]
      have hF : f (C.vertexAt (prefixIndex b ⟨(g i).val,hG⟩)) = new ⟨(g i).val,hG⟩ :=
        C.prefixDetourLabel_at_prefix b ⟨(g i).val,hG⟩
      rw [hF]
      rfl
    · rw [spliceVertexAt,dif_neg hi]
      have hG : ¬ (g i).val < b.val + 1 := fun h => hi (Nat.le_of_lt_succ h)
      rw [spliceLabel,dif_neg hG]
      change Sum.inl (old (oldSpliceIndex b i _)) =
        Sum.inl (old ⟨(g i).val - (b.val + 1) + 1,_⟩)
      apply congrArg Sum.inl
      apply congrArg old
      apply Fin.ext
      change i.val - b.val = i.val - (b.val + 1) + 1
      omega
  let G := H.spliceVertex F x hinge
  let M := G.underlyingOn {e | ∀ j, B.spliceEdgeAt C b j ≠ e}
  let v := B.spliceVertexAt C hB b
  change NonInterlacing (fun i => M.connectedComponentMk (v i))
  intro i j k l hij hjk hkl hik hjl
  have hEq (r s : Fin (b.val + B.length)) :
      M.connectedComponentMk (v r) = M.connectedComponentMk (v s) ↔
        spliceLabel old new hB (g r) = spliceLabel old new hB (g s) := by
    rw [← hLab r,← hLab s]
    have hReach : M = G.underlyingOn (spliceAllowed P Q) := by
      unfold M
      rw [B.spliceDetourSet_eq C hB b]
    rw [hReach]
    exact ⟨fun he => (hExact _ _).mpr (ConnectedComponent.exact he),
      fun he => ConnectedComponent.sound ((hExact _ _).mp he)⟩
  exact (hEq i j).mpr (hOrder _ _ _ _ (hLT hij) (hLT hjk) (hLT hkl)
    ((hEq i k).mp hik) ((hEq j l).mp hjl))

end Flow8.DevosSeed.LinkageObstruction.OrderedBoundary
