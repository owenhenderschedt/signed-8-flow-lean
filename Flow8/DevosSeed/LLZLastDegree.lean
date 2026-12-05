import Flow8.DevosSeed.LLZSubcubicInduction
import Flow8.DevosSeed.LLZCubicFiberDichotomy
import Flow8.DevosSeed.LLZLastOnBoundary
import Flow8.DevosSeed.LLZThreeSplice

/-! The degree-three elimination in LLZ Claim 6.6. The large-fibre
replacement uses the two-pair theorem. The one-edge replacement is
isolated as a geometric splice with no further linkage theorem. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

universe u

section Local

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T} {d : Bool} (D : M.LastExteriorArms d)

/-- If the local fibre is bridgeless, two-connectedness and the exact
local four-port obstruction produce the required local minor. -/
theorem PartialPairMinor.LastExteriorArms.exists_local_minor_of_bridgeless
    (hBase : SubcubicOrderedTwoPair.{u})
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hMark : G.subgraphDegree A D.originalMark = 2)
    (hNo : ¬ HasWeakTwoLinks G A T)
    (hBr : G.BridgelessOn (G.fiberEdges M.contraction D.oldOwner))
    (hSize : 4 ≤ Fintype.card (OwnerFiber M.owner D.oldOwner))
    (hB : 2 ≤ M.boundary.length) (hX : D.oldOwner = M.spliceOrigin hB) :
    Nonempty (OrderedPairMinor (M.spliceFiber hB) Finset.univ (D.terminalsAtSpliceOrigin hB hX)) := by
  classical
  let F := D.localGraph
  have hEQ : F.underlyingOn (↑(Finset.univ : Finset ↥(G.fiberEdges M.contraction D.oldOwner)) : Set _) =
      F.underlying := by
    ext x y
    simp [SignedGraph.underlyingOn,SignedGraph.underlying,SignedGraph.Adj]
  have hTwo := G.fiberGraph_twoConnected M.contraction D.oldOwner hMax hBr
    (show 3 ≤ Fintype.card (OwnerFiber M.owner D.oldOwner) by omega)
  have hMin := G.fiberGraph_min_degree_two M.contraction D.oldOwner hLoop hBr
    (show 2 ≤ Fintype.card (OwnerFiber M.owner D.oldOwner) by omega)
  have hFMax (x : OwnerFiber M.owner D.oldOwner) : F.subgraphDegree Finset.univ x ≤ 3 := by
    rw [F.subgraphDegree_univ]
    have hSum := G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner x
    have hTop := hMax x.val
    change G.subgraphDegree A x.val = F.degree x + _ at hSum
    omega
  obtain ⟨K⟩ := hBase (OwnerFiber M.owner D.oldOwner) ↥(G.fiberEdges M.contraction D.oldOwner)
    F Finset.univ D.localPairTerminals (hEQ.symm ▸ hTwo)
    (fun f _ => G.fiberGraph_loopless M.contraction D.oldOwner hLoop f) hFMax
    (D.localPair_injective_of_min_degree hMin hMax hMark)
    (fun i => (F.subgraphDegree_univ _).symm ▸ (D.localPair_degree_two_of_min_degree hMin hMax hMark i).le)
    (D.no_local_two_links hNo)
  have lift (x : Fin M.vertexCount) (he : D.oldOwner = x) :
      Nonempty (OrderedPairMinor (G.fiberGraph M.contraction x) Finset.univ
        (fun t => ⟨(D.localPairTerminals t).val,(D.localPairTerminals t).property.trans he⟩)) := by
    subst x
    exact ⟨K⟩
  exact lift _ hX

end Local

/-- The elementary exceptional splice in Claim 6.6, for a fibre
consisting of exactly one edge. -/
def DegreeThreeK2Improves : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E) (m : ℕ) (T : PairTerminals V (m + 1))
    (M : PartialPairMinor G A T) (d : Bool) (D : M.LastExteriorArms d)
    (hB : 2 ≤ M.boundary.length),
    D.oldOwner = M.spliceOrigin hB → M.H.degree D.oldOwner = 3 →
    Function.Injective (M.owner ∘ T) → ¬ HasWeakTwoLinks G A T →
    (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree A v ≤ 3) → (∀ a, G.subgraphDegree A (T a) = 2) →
    Fintype.card (OwnerFiber M.owner D.oldOwner) = 2 →
    D.localGraph.degree (⟨D.originalMark,rfl⟩ : OwnerFiber M.owner D.oldOwner) = 1 →
    (G.fiberEdges M.contraction D.oldOwner).card = 1 →
    ∃ N : PartialPairMinor G A T, M.score < N.score

section Global

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable (M : PartialPairMinor G A T)

/-- An optimal partial boundary cannot have a degree-three last
terminal once the terminal images are distinct. -/
theorem PartialPairMinor.last_degree_two_of_maximal
    (hBase : SubcubicOrderedTwoPair.{u}) (hK2 : DegreeThreeK2Improves.{u})
    (hm : 2 ≤ m) (d : Bool)
    (hTwo : Linkage.TwoConnected (G.underlyingOn (↑A : Set E)))
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hTD : ∀ a, G.subgraphDegree A (T a) = 2)
    (hNo : ¬ HasWeakTwoLinks G A T)
    (hReduce : G.NoContractibleMarkedShore A T)
    (hRich : TerminalRichTwoCuts G A T)
    (hInj : Function.Injective (M.owner ∘ T))
    (hOpt : ∀ N : PartialPairMinor G A T, N.score ≤ M.score) :
    M.H.degree (M.owner (T (Fin.last m,d))) = 2 := by
  classical
  let x := M.owner (T (Fin.last m,d))
  have hXNe : x ≠ M.owner (T (Fin.last m,!d)) := by
    intro h
    have hb := congrArg Prod.snd (hInj h)
    cases d <;> contradiction
  have hHQ : M.H.underlyingOn (↑(Finset.univ : Finset ↥M.retained) : Set _) = M.H.underlying := by
    ext a b
    simp [SignedGraph.underlyingOn,SignedGraph.underlying,SignedGraph.Adj]
  have hHTwo := hHQ.symm ▸ M.twoConnected
  have hLow := M.H.subgraphDegree_ge_two_of_connected_bridgeless
    hHTwo.connected (M.H.bridgelessOn_of_linkageTwoConnected hHTwo) hXNe
  rw [M.H.subgraphDegree_univ] at hLow
  by_contra hn
  have hTop : M.H.degree x ≤ 3 := M.subcubic x
  have h₃ : M.H.degree x = 3 := by change M.H.degree x ≠ 2 at hn; omega
  have hRichH := SupportContraction.terminalRichTwoCuts_quotient G M.contraction M.ownerOnto hRich
  obtain ⟨i,hi⟩ := M.last_end_on_perimeter hm d hNo hInj hRichH
  let P := M.rotateBoundary i
  have hB : 2 ≤ P.boundary.length := by
    have h := Fintype.card_le_of_injective P.boundary.position P.boundary.positionDistinct
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at h
    omega
  have hX : P.owner (T (Fin.last m,d)) = P.spliceOrigin hB := by
    let z : Fin M.boundary.length := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    change x = M.boundary.vertexAt (CircleInterval.rotate i z)
    have hIdx : CircleInterval.rotate i z = i := rotate_zero i
    rw [hIdx]
    exact hi.symm
  obtain ⟨D⟩ := P.last_exterior_arms hm d hNo hInj hRichH h₃
  have hCut (S : Finset V) (hS : S.Nonempty) (hP : S ≠ Finset.univ) :
      2 ≤ (G.boundaryOn A S).card := by
    obtain ⟨a,ha⟩ := hS
    obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
      by_contra! hn
      exact hP (Finset.eq_univ_of_forall hn)
    exact G.boundaryOn_card_ge_two_of_reachable (G.bridgelessOn_of_linkageTwoConnected hTwo)
      (hTwo.connected b a) hb ha
  have hIrred (S : Finset V) (hS : G.ConnectedOn (G.edgesInside A S) S)
      (hFree : ∀ j, T j ∉ S) (hCut : (G.boundaryOn A S).card = 3) : S.card ≤ 1 :=
    hReduce S hS hCut.le (fun j _ hj _ => (hFree j hj).elim) (fun j hj => (hFree j hj).elim)
  have hMark : G.subgraphDegree A D.originalMark = 2 := hTD (Fin.last m,d)
  have hImprove : ∃ N : PartialPairMinor G A T, P.score < N.score := by
    rcases D.cubic_fiber_dichotomy h₃ hInj hRich hCut hLoop hMax hMark hIrred with ⟨hBr,hSize⟩ | ⟨hS,hD,hE⟩
    · obtain ⟨K⟩ := D.exists_local_minor_of_bridgeless hBase hLoop hMax hMark hNo hBr hSize hB hX
      exact D.exists_better_of_local_minor hB hX h₃ hInj hNo K
    · exact hK2 V E G A m T P d D hB hX h₃ hInj hNo hLoop hMax hTD hS hD hE
  obtain ⟨N,hN⟩ := hImprove
  rw [show P.score = M.score from M.score_rotateBoundary i] at hN
  exact (not_lt_of_ge (hOpt N)) hN

end Global
end Flow8.DevosSeed.LinkageObstruction
