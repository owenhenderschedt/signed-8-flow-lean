import Flow8.DevosSeed.LLZSubcubic
import Flow8.DevosSeed.LLZReducedTwoCuts
import Flow8.DevosSeed.STPackageMinor
import Flow8.LightCap

/-! Reduction and bookkeeping for the induction on terminal pairs.
The only step-specific input is saturation of an optimal partial minor
in a small-shore-reduced subcubic graph. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph

set_option linter.unusedSectionVars false

universe u

section Composition

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Flow8.SignedGraph V E} {A : Finset E} {k : ℕ} {T : PairTerminals V k}

/-- A minor of a candidate quotient is a minor of the original support.
The edge equivalence just removes the inner subtype, and is also applied
to the circular boundary and its attachment components. -/
noncomputable def _root_.Flow8.SignedGraph.TwoPairCandidate.composeOrderedMinor
    (M : G.TwoPairCandidate A T)
    (N : OrderedPairMinor (quotientBy G M.owner M.R) Finset.univ (M.owner ∘ T)) :
    OrderedPairMinor G A T := by
  classical
  let H := quotientBy G M.owner M.R
  let Q := quotientBy H N.owner N.retained
  let R := SupportContraction.flattenRetained N.retained
  let q := N.owner ∘ M.owner
  let J := quotientBy G q R
  let e := flattenRetainedEquiv N.retained
  have hJ : Q.reindex (Equiv.refl _) e = J := G.quotientBy_flatten_edges M.owner N.owner N.retained
  have hS : G.SupportContraction A q R := M.contraction.compose N.owner rfl
    ⟨N.retainedSub,N.deletedInternal,N.connectedFiber⟩
  refine {
    vertexCount := N.vertexCount
    owner := q
    ownerOnto := N.ownerOnto.comp M.onto
    retained := R
    retainedSub := hS.retained_subset
    deletedInternal := hS.deletedInternal
    connectedFiber := hS.connectedFiber
    twoConnected := ?_
    terminalDegree := ?_
    otherDegree := ?_
    boundary := ?_ }
  · change Linkage.TwoConnected J.underlying
    rw [← hJ,underlying_reindex_edges]
    exact N.twoConnected
  · intro i
    change J.degree (q (T i)) = 2
    rw [← hJ]
    exact (Q.degree_reindex (Equiv.refl _) e (q (T i))).trans (N.terminalDegree i)
  · intro v hv
    change J.degree v = 3
    rw [← hJ]
    exact (Q.degree_reindex (Equiv.refl _) e v).trans (N.otherDegree v hv)
  · change OrderedBoundary J (q ∘ T)
    rw [← hJ]
    exact N.boundary.reindex (Equiv.refl _) e

end Composition

/-- The induction step on the reduced input, expressed as saturation of
the best partial boundary. The two-cut invariant is proved on the input
below and does not need to be an assumption on the final theorem. -/
def ReducedSubcubicStep : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Flow8.SignedGraph V E) (A : Finset E) (k : ℕ) (T : PairTerminals V (k + 1)),
    2 ≤ k → Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
    (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree A v ≤ 3) → Function.Injective T →
    (∀ i, G.subgraphDegree A (T i) = 2) → ¬ HasWeakTwoLinks G A T →
    G.NoContractibleMarkedShore A T → TerminalRichTwoCuts G A T →
    ∀ N : PartialPairMinor G A T, (∀ L : PartialPairMinor G A T, L.score ≤ N.score) →
    Fintype.card (Fin (k + 1) × Bool) ≤ N.score

/-- The subcubic ordered linkage theorem from its two-pair case and
the reduced saturation step. -/
theorem subcubicOrderedPairs_of_twoPair_of_reducedStep
    (hBase : SubcubicOrderedTwoPair.{u}) (hStep : ReducedSubcubicStep.{u}) :
    SubcubicOrderedPairs.{u} := by
  classical
  let P (k : ℕ) : Prop :=
    ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Flow8.SignedGraph V E) (A : Finset E) (T : PairTerminals V k),
      2 ≤ k → Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
      (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
      (∀ v, G.subgraphDegree A v ≤ 3) → Function.Injective T →
      (∀ i, G.subgraphDegree A (T i) ≤ 2) → ¬ HasWeakTwoLinks G A T →
      Nonempty (OrderedPairMinor G A T)
  suffices hAll : ∀ k, P k by
    intro V E _ _ _ _ G A k
    exact hAll k V E G A
  intro k
  induction k with
  | zero => intro V E _ _ _ _ G A T hk; omega
  | succ k ih =>
    intro V E _ _ _ _ G A T hk hTwo hLoop hMax hInj hTD hNo
    by_cases hk' : k < 2
    · have he : k = 1 := by omega
      subst k
      exact hBase V E G A T hTwo hLoop hMax hInj hTD hNo
    have hK : 2 ≤ k := by omega
    have hBr := G.bridgelessOn_of_linkageTwoConnected hTwo
    have hTD' (i : Fin (k + 1) × Bool) : G.subgraphDegree A (T i) = 2 := by
      have hne : (i.1,i.2) ≠ (i.1,!i.2) := by
        intro h
        cases hi : i.2 <;> simpa [hi] using congrArg Prod.snd h
      exact le_antisymm (hTD i) (G.subgraphDegree_ge_two_of_connected_bridgeless hTwo.connected hBr
        (fun h => hne (hInj h)))
    obtain ⟨C,hC⟩ := G.exists_reduced_two_pair_candidate hk hTwo hBr hMax hLoop hInj hTD' hNo
    let H := quotientBy G C.owner C.R
    let U : PairTerminals C.carrier (k + 1) := C.owner ∘ T
    have hEQ : H.underlyingOn (↑(Finset.univ : Finset (↥C.R)) : Set (↥C.R)) = H.underlying := by
      ext x y
      simp [SignedGraph.underlyingOn,SignedGraph.underlying,SignedGraph.Adj]
    have hHTwo : Linkage.TwoConnected (H.underlyingOn (↑(Finset.univ : Finset (↥C.R)) : Set (↥C.R))) :=
      hEQ.symm ▸ C.two
    have hHLoop e (_ : e ∈ (Finset.univ : Finset ↥C.R)) := C.loopless e
    have hHMax v : H.subgraphDegree Finset.univ v ≤ 3 := (H.subgraphDegree_univ v).symm ▸ C.degreeMax v
    have hHInj : Function.Injective U := C.termInj
    have hHTD (i : Fin (k + 1) × Bool) : H.subgraphDegree Finset.univ (U i) = 2 :=
      (H.subgraphDegree_univ _).symm ▸ C.termDegree i
    have hHNo : ¬ HasWeakTwoLinks H Finset.univ U := C.noLink G hNo
    letI : Nonempty (↑((Finset.univ : Finset C.carrier) : Set C.carrier)) :=
      ⟨⟨U (⟨0,by omega⟩,false),Finset.mem_univ _⟩⟩
    have hHC : H.ConnectedOn Finset.univ Finset.univ := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨p⟩ := hHTwo.connected a.val b.val
      exact ⟨p.induce _ (fun _ _ => Finset.mem_univ _)⟩
    have hRich := H.terminalRichTwoCuts_of_noContractibleMarkedShore hk hHC
      (H.bridgelessOn_of_linkageTwoConnected hHTwo) hHLoop hHMax hHInj hHTD hC
    obtain ⟨B⟩ := ih C.carrier ↥C.R H Finset.univ (initialPairs U) hK hHTwo hHLoop hHMax
      (initialPairs_injective hHInj) (fun i => (hHTD (i.1.castSucc,i.2)).le) (no_initial_weakLinks H hHNo)
    obtain ⟨N,hN⟩ := PartialPairMinor.exists_maximal ⟨PartialPairMinor.ofInitial H B⟩
    have hSat := hStep C.carrier ↥C.R H Finset.univ k U hK hHTwo hHLoop hHMax
      hHInj hHTD hHNo hC hRich N hN
    exact ⟨C.composeOrderedMinor (N.complete hHNo hSat)⟩

end Flow8.DevosSeed.LinkageObstruction
