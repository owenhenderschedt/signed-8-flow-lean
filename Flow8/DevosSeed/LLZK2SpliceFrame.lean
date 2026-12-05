import Flow8.DevosSeed.LLZSpliceFrame
import Flow8.DevosSeed.LLZSpliceDetours

/-! Splice a single concrete local edge into the old circular frame.
A two-step index chart reuses the general seam arithmetic. Only its
first edge is used, so the resulting frame has no auxiliary edge. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {W J U L : Type*} [DecidableEq W] [DecidableEq U]
variable {H : SignedGraph W J} {F : SignedGraph U L} {k : ℕ} {T : PairTerminals W k}
variable (B : OrderedBoundary H T)

namespace OrderedBoundary

private def chartGraph (F : SignedGraph U L) (e : L) : SignedGraph U Bool where
  vertex flag bit := F.vertex e (if flag then !bit else bit)
  outward _ b := b

private def chartBoundary (e : L) (b : Bool) (hNe : F.vertex e b ≠ F.vertex e (!b)) :
    OrderedBoundary (chartGraph F e) (fun t : Fin 0 × Bool => Fin.elim0 t.1) where
  length := 2
  vertexAt i := if i.val = 0 then F.vertex e b else F.vertex e (!b)
  edgeAt i := decide (i.val = 1)
  vertexDistinct := by
    intro i j he
    fin_cases i <;> fin_cases j <;> try rfl
    · exact (hNe he).elim
    · exact (hNe he.symm).elim
  edgeDistinct := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  step := by
    intro i
    refine ⟨b,?_⟩
    fin_cases i
    · exact ⟨rfl,rfl⟩
    · refine ⟨rfl,?_⟩
      change F.vertex e (!(!b)) = F.vertex e b
      rw [Bool.not_not]
  position t := Fin.elim0 t.1
  positionDistinct := fun a => Fin.elim0 a.1
  terminalAt := fun t => Fin.elim0 t.1
  alternate := fun i => Fin.elim0 i
  nonInterlacing := by
    intro a b c d hab hbc hcd
    have hD := d.isLt
    change a.val < b.val at hab
    change b.val < c.val at hbc
    change c.val < d.val at hcd
    omega

variable (hB : 2 ≤ B.length)
variable (e : L) (b : Bool) (hNe : F.vertex e b ≠ F.vertex e (!b))

private abbrev chartStop : Fin 2 := 1
private def toRealEdge (e : L) : (J ⊕ Bool) → (J ⊕ L) := Sum.elim Sum.inl (fun _ => .inr e)

/-- The spliced cycle replaces old index zero by both distinct local
vertices, listed in their orientation along the single local edge. -/
def twoSpliceVertexAt (i : Fin (1 + B.length)) :
    RefinedVertices (B.vertexAt (B.origin (by omega : 0 < B.length))) U :=
  B.spliceVertexAt (chartBoundary e b hNe) (by omega) chartStop i

/-- The auxiliary chart edge never occurs here. Only the single actual
local edge and the original perimeter edge IDs are retained. -/
def twoSpliceEdgeAt (i : Fin (1 + B.length)) : J ⊕ L :=
  toRealEdge e (B.spliceEdgeAt (chartBoundary e b hNe) chartStop i)

theorem twoSpliceVertexAt_injective : Function.Injective (B.twoSpliceVertexAt hB e b hNe) :=
  B.spliceVertexAt_injective (chartBoundary e b hNe) (by omega) chartStop

def twoSpliceOldPos (j : Fin B.length) : Fin (1 + B.length) := B.oldSplicePos chartStop j

theorem twoSpliceEdgeAt_local (i : Fin (1 + B.length)) (hi : i.val = 0) :
    B.spliceEdgeAt (chartBoundary e b hNe) chartStop i = Sum.inr false := by
  have hh : i.val < chartStop.val := by change i.val < 1; omega
  rw [spliceEdgeAt,dif_pos hh]
  change Sum.inr (decide (i.val = 1)) = Sum.inr false
  simp [hi]

theorem twoSpliceEdgeAt_old (j : Fin B.length) :
    B.twoSpliceEdgeAt e b hNe (B.twoSpliceOldPos j) = Sum.inl (B.edgeAt j) := by
  exact congrArg (toRealEdge e) (B.spliceEdgeAt_old (chartBoundary e b hNe) chartStop j)

theorem twoSpliceVertexAt_old (j : Fin B.length)
    (hj : j ≠ B.origin (by omega : 0 < B.length)) :
    B.twoSpliceVertexAt hB e b hNe (B.twoSpliceOldPos j) =
      .inl ⟨B.vertexAt j,fun he => hj (B.vertexDistinct he)⟩ :=
  B.spliceVertexAt_old (chartBoundary e b hNe) (by omega) chartStop j hj

theorem twoSpliceVertexAt_first :
    B.twoSpliceVertexAt hB e b hNe ⟨0,by omega⟩ = .inr (F.vertex e b) := by
  let C := chartBoundary e b hNe
  let j : Fin 2 := 0
  exact B.spliceVertexAt_local C (by omega) chartStop j (by exact Nat.zero_le _)

theorem twoSpliceVertexAt_second :
    B.twoSpliceVertexAt hB e b hNe ⟨1,by omega⟩ = .inr (F.vertex e (!b)) := by
  let C := chartBoundary e b hNe
  let j : Fin 2 := 1
  exact B.spliceVertexAt_local C (by omega) chartStop j le_rfl

theorem twoSpliceEdgeAt_injective : Function.Injective (B.twoSpliceEdgeAt e b hNe) := by
  intro i j hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · have hIdx : B.twoSpliceOldPos (oldSpliceIndex chartStop j (by change 1 ≤ j.val; omega)) = j := by
      apply Fin.ext
      change 1 + (j.val - 1) = j.val
      omega
    rw [← hIdx,B.twoSpliceEdgeAt_old] at hij
    change toRealEdge e (B.spliceEdgeAt (chartBoundary e b hNe) chartStop i) = _ at hij
    rw [B.twoSpliceEdgeAt_local e b hNe i hi] at hij
    contradiction
  · have hIdx : B.twoSpliceOldPos (oldSpliceIndex chartStop i (by change 1 ≤ i.val; omega)) = i := by
      apply Fin.ext
      change 1 + (i.val - 1) = i.val
      omega
    rw [← hIdx,B.twoSpliceEdgeAt_old] at hij
    change _ = toRealEdge e (B.spliceEdgeAt (chartBoundary e b hNe) chartStop j) at hij
    rw [B.twoSpliceEdgeAt_local e b hNe j hj] at hij
    contradiction
  · let i' := oldSpliceIndex chartStop i (by change 1 ≤ i.val; omega)
    let j' := oldSpliceIndex chartStop j (by change 1 ≤ j.val; omega)
    have hi' : B.twoSpliceOldPos i' = i := by
      apply Fin.ext
      change 1 + (i.val - 1) = i.val
      omega
    have hj' : B.twoSpliceOldPos j' = j := by
      apply Fin.ext
      change 1 + (j.val - 1) = j.val
      omega
    rw [← hi',← hj',B.twoSpliceEdgeAt_old,B.twoSpliceEdgeAt_old] at hij
    exact hi' ▸ hj' ▸ congrArg B.twoSpliceOldPos (B.edgeDistinct (Sum.inl.inj hij))

/-- The concrete perimeter step follows the actual local edge; the
indexed chart's other edge is not used. -/
theorem twoSplice_step
    (hinge : ∀ (a : J) (s : Bool), H.vertex a s = B.vertexAt (B.origin (by omega)) → U)
    (exitHinge : ∀ (s : Bool)
      (hs : H.vertex (B.edgeAt (B.origin (by omega))) s = B.vertexAt (B.origin (by omega))),
      hinge (B.edgeAt (B.origin (by omega))) s hs = F.vertex e (!b))
    (entryHinge : ∀ (s : Bool)
      (hs : H.vertex (B.edgeAt (prev (B.origin (by omega)))) s = B.vertexAt (B.origin (by omega))),
      hinge (B.edgeAt (prev (B.origin (by omega)))) s hs = F.vertex e b) :
    ∀ i, ∃ s : Bool,
      (H.spliceVertex F _ hinge).vertex (B.twoSpliceEdgeAt e b hNe i) s =
        B.twoSpliceVertexAt hB e b hNe i ∧
      (H.spliceVertex F _ hinge).vertex (B.twoSpliceEdgeAt e b hNe i) (!s) =
        B.twoSpliceVertexAt hB e b hNe (next i) := by
  intro i
  let C := chartBoundary e b hNe
  let F' := chartGraph F e
  obtain ⟨s,hs,ht⟩ := B.splice_step C hB (by change 0 < 2; decide) chartStop hinge exitHinge entryHinge i
  have tr (s : Bool) :
      (H.spliceVertex F _ hinge).vertex (B.twoSpliceEdgeAt e b hNe i) s =
      (H.spliceVertex F' _ hinge).vertex (B.spliceEdgeAt C chartStop i) s := by
    by_cases hi : i.val = 0
    · change (H.spliceVertex F _ hinge).vertex
        (toRealEdge e (B.spliceEdgeAt C chartStop i)) s = _
      rw [B.twoSpliceEdgeAt_local e b hNe i hi]
      rfl
    · have hlt : ¬ i.val < chartStop.val := by change ¬ i.val < 1; omega
      change (H.spliceVertex F _ hinge).vertex
        (toRealEdge e (B.spliceEdgeAt C chartStop i)) s = _
      rw [spliceEdgeAt,dif_neg hlt]
      rfl
  exact ⟨s,(tr s).trans hs,(tr (!s)).trans ht⟩

theorem twoSplice_detour_set (hOnly : ∀ a : L, a = e) :
    {a : J ⊕ L | ∀ i, B.twoSpliceEdgeAt e b hNe i ≠ a} =
      spliceAllowed {a : J | ∀ j, B.edgeAt j ≠ a} (∅ : Set L) := by
  ext a
  cases a with
  | inl a =>
    change (∀ i, B.twoSpliceEdgeAt e b hNe i ≠ Sum.inl a) ↔ ∀ j, B.edgeAt j ≠ a
    refine ⟨fun h j he => h (B.twoSpliceOldPos j) ((B.twoSpliceEdgeAt_old e b hNe j).trans
      (congrArg Sum.inl he)),?_⟩
    intro h i hi
    by_cases hI : i.val = 0
    · change toRealEdge e (B.spliceEdgeAt (chartBoundary e b hNe) chartStop i) = Sum.inl a at hi
      rw [B.twoSpliceEdgeAt_local e b hNe i hI] at hi
      contradiction
    · let j := oldSpliceIndex chartStop i (by change 1 ≤ i.val; omega)
      have hIdx : B.twoSpliceOldPos j = i := by
        apply Fin.ext
        change 1 + (i.val - 1) = i.val
        omega
      rw [← hIdx,B.twoSpliceEdgeAt_old] at hi
      exact h j (Sum.inl.inj hi)
  | inr a =>
    change (∀ i, B.twoSpliceEdgeAt e b hNe i ≠ Sum.inr a) ↔ False
    let z : Fin (1+B.length) := ⟨0,by omega⟩
    refine ⟨fun h => h z ?_,False.elim⟩
    change toRealEdge e (B.spliceEdgeAt (chartBoundary e b hNe) chartStop z) = _
    rw [B.twoSpliceEdgeAt_local e b hNe z rfl,hOnly a]
    rfl

end OrderedBoundary
end Flow8.DevosSeed.LinkageObstruction
